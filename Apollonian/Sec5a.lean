module

public import Apollonian.Sec5a1
public import Apollonian.Sec5a2

/-!
# Section 5.1: Infinite Volume Counting Statements (`Apollonian.Sec5a`)

Barrel re-export of `Apollonian.Sec5a1` (positive primitive null cone `IsPrimitivePositiveNull`,
Lemma 5.1 eqs. (5.1)–(5.3), splitting exponent (5.11), mod-$q$ stabilizer (5.14) with
`ball_inputs`, Claim (5.18) proved outright via 5×5 `Matrix.adjugate` with `lift_inputs`, and
Lemma 5.2 eq. (5.12)) and `Apollonian.Sec5a2` (Lemma 5.3 eq. (5.22), Lemma 5.4 eq. (5.23),
quadratic spin-norm comparison eq. (5.24), canonical `sec5Params`, `sec5Params_at5_of_rootSlot`,
the `Sec3.Chosen sec5Params` bridge, and live-input witnesses `large_data`, `live_inputs`,
`sec5a_joint_witness`).

Claims false as printed (`Printed.eq_5_15`, `Printed.lemma_5_4`) together with auxiliary
refutation variants (`Variant.weakPlus`, `Variant.unqualifiedSigned`, `Variant.plusBox`) live in
the leaf file `Apollonian.Sec5a_Printed` (not imported here).
-/
