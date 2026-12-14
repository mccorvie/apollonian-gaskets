module

public import Statements
import Apollonian.Sec3

/-!
Solution module proving every target theorem declared in `Challenge.lean`
from the library `Apollonian`.

Delegates directly to `Apollonian.Sec3.theorem_1_2` (which reduces to `Apollonian.Sec3.by_arcs`
and downstream `Sec5a`–`Sec9`).
-/

public section

namespace Apollonian

/-- Paper: Theorem 1.2, p. 3. Solution target proved from `Apollonian.*`. -/
public theorem bourgain_kontorovich_local_global : TargetStatement :=
  Apollonian.Sec3.theorem_1_2

end Apollonian
