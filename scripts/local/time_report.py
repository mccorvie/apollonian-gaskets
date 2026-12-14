#!/usr/bin/env python3
"""Aggregate total subagent runtime and token usage by agent type (role) and model.

Reads completed runs from `.formalizer/state.db` (`runs` table) and in-flight
claimed tasks (`tasks` table) to report both completed and currently-active wall time.

    python3 scripts/local/time_report.py [--root .] [--json]
"""
from __future__ import annotations

import argparse
import datetime
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import db  # noqa: E402


def fmt_duration(seconds: float) -> str:
    s = max(0, int(round(seconds)))
    h, rem = divmod(s, 3600)
    m, sec = divmod(rem, 60)
    if h:
        return f"{h}h {m:02d}m {sec:02d}s"
    if m:
        return f"{m}m {sec:02d}s"
    return f"{sec}s"


def parse_iso_utc(ts: str) -> float | None:
    if not ts:
        return None
    try:
        dt = datetime.datetime.fromisoformat(ts.replace("Z", "+00:00"))
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=datetime.timezone.utc)
        return dt.timestamp()
    except ValueError:
        return None


def compute_report(root: Path) -> dict:
    db.init_db(root)
    conn = db.connect(root)
    now_ts = datetime.datetime.now(datetime.timezone.utc).timestamp()
    try:
        by_role_rows = conn.execute(
            """
            SELECT role,
                   COUNT(*) AS runs,
                   SUM(CASE WHEN outcome IN ('ready', 'landed', 'approve') THEN 1 ELSE 0 END) AS ok_runs,
                   COALESCE(SUM(duration_s), 0.0) AS total_s,
                   COALESCE(AVG(duration_s), 0.0) AS avg_s,
                   COALESCE(SUM(COALESCE(tokens_in, 0)), 0) AS tokens_in,
                   COALESCE(SUM(COALESCE(tokens_out, 0)), 0) AS tokens_out
              FROM runs
             GROUP BY role
             ORDER BY total_s DESC, role ASC
            """
        ).fetchall()
        by_role_model_rows = conn.execute(
            """
            SELECT role, provider, model,
                   COUNT(*) AS runs,
                   COALESCE(SUM(duration_s), 0.0) AS total_s,
                   COALESCE(SUM(COALESCE(tokens_in, 0)), 0) AS tokens_in,
                   COALESCE(SUM(COALESCE(tokens_out, 0)), 0) AS tokens_out
              FROM runs
             GROUP BY role, provider, model
             ORDER BY role ASC, total_s DESC
            """
        ).fetchall()
        active_rows = conn.execute(
            """
            SELECT id, role, target_file, updated_at
              FROM tasks
             WHERE status = 'claimed'
             ORDER BY id ASC
            """
        ).fetchall()
    finally:
        conn.close()

    by_role = [dict(r) for r in by_role_rows]
    by_role_model = [dict(r) for r in by_role_model_rows]
    active: list[dict] = []
    active_by_role: dict[str, float] = {}
    wt_root = root.parent / f"{root.name}-wt"
    for r in active_rows:
        prompt_file = wt_root / f"{r['role']}-{r['id']}" / ".agent" / "PROMPT.md"
        if prompt_file.is_file():
            started_ts = prompt_file.stat().st_mtime
        else:
            started_ts = parse_iso_utc(r["updated_at"])
        elapsed = round(max(0.0, now_ts - started_ts), 1) if started_ts is not None else 0.0
        active.append({
            "task_id": int(r["id"]),
            "role": r["role"],
            "target_file": r["target_file"] or "-",
            "elapsed_s": elapsed,
        })
        active_by_role[r["role"]] = active_by_role.get(r["role"], 0.0) + elapsed

    completed_total_s = round(sum(r["total_s"] for r in by_role), 2)
    active_total_s = round(sum(a["elapsed_s"] for a in active), 2)
    return {
        "completed_total_s": completed_total_s,
        "active_total_s": active_total_s,
        "combined_total_s": round(completed_total_s + active_total_s, 2),
        "by_role": by_role,
        "by_role_model": by_role_model,
        "active": active,
        "active_by_role_s": {k: round(v, 1) for k, v in sorted(active_by_role.items())},
    }


def format_human(rep: dict) -> str:
    lines: list[str] = ["Subagent Runtime Summary", "=" * 72]
    lines.append("\nCompleted Runs by Agent Type (Role):")
    if not rep["by_role"]:
        lines.append("  (none completed yet)")
    else:
        lines.append(f"  {'Role':<15} {'Runs':>5} {'OK':>4} {'Total Time':>12} {'Avg Time':>10} {'Tokens In':>12}")
        lines.append("  " + "-" * 64)
        for r in rep["by_role"]:
            lines.append(
                f"  {r['role']:<15} {r['runs']:>5} {r['ok_runs']:>4} "
                f"{fmt_duration(r['total_s']):>12} {fmt_duration(r['avg_s']):>10} {r['tokens_in']:>12,}"
            )
    if rep["by_role_model"]:
        lines.append("\nCompleted Runs by Role / Provider / Model:")
        lines.append(f"  {'Role':<12} {'Provider':<8} {'Model':<26} {'Runs':>5} {'Total Time':>12}")
        lines.append("  " + "-" * 68)
        for r in rep["by_role_model"]:
            lines.append(
                f"  {r['role']:<12} {r['provider']:<8} {r['model']:<26} {r['runs']:>5} {fmt_duration(r['total_s']):>12}"
            )
    if rep["active"]:
        lines.append("\nIn-Flight Subagents (Live Elapsed):")
        for a in rep["active"]:
            lines.append(f"  task #{a['task_id']:<3} {a['role']:<12} {a['target_file']:<28} {fmt_duration(a['elapsed_s']):>10}")
        lines.append("  In-flight subtotal by role: " + ", ".join(
            f"{role}={fmt_duration(sec)}" for role, sec in rep["active_by_role_s"].items()
        ))
    lines.append("\n" + "=" * 72)
    lines.append(
        f"Totals: completed={fmt_duration(rep['completed_total_s'])} | "
        f"in-flight={fmt_duration(rep['active_total_s'])} | "
        f"combined={fmt_duration(rep['combined_total_s'])}"
    )
    return "\n".join(lines) + "\n"


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description="Report total subagent runtime by role and model.")
    p.add_argument("--root", default=".")
    p.add_argument("--json", action="store_true")
    args = p.parse_args(argv)
    rep = compute_report(Path(args.root).resolve())
    if args.json:
        print(json.dumps(rep, indent=2))
    else:
        sys.stdout.write(format_human(rep))
    return 0


if __name__ == "__main__":
    sys.exit(main())
