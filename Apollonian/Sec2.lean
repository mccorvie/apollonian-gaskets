module

public import Apollonian.Sec2a
public import Apollonian.Sec2b
public import Apollonian.Sec2c

/-!
# Section 2: Preliminaries I — the Apollonian group and its subgroups

Bourgain–Kontorovich, *On the local-global conjecture for integral Apollonian gaskets*, §2,
pp. 4–11. Following the project's file-size rule (`AGENTS.md`: split at ≤ 40 declarations),
the section is digested in three parts (in paper order), re-exported here:

* `Apollonian.Sec2a` — §2.1 (Descartes theorem, `Γ`, `SO_F` over rings) and §2.2 up to p. 8
  (`C₁`, `J`, `ρ`, `T₁`, `T₂`, `C₂`, (2.5)–(2.7));
* `Apollonian.Sec2b` — §2.2 from p. 8 (`Λ(2)`, `Ξ`, `ξ_{x,y}`, Lemma 2.1, (2.8)–(2.16)) and
  §2.3 up to `ι₀` (index of `Γ(q)`, `F̃`, `ι₀`);
* `Apollonian.Sec2c` — §2.3 from p. 10 (conjugation `K`, `ι` (2.18), `Γ̃`, Lemma 2.2,
  Lemma 2.3, Remark 2.4, eq. (1.1)).

Claims false as printed are in the leaf file `Apollonian.Sec2_Printed` (not imported here).
-/
