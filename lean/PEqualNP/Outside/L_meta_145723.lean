import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145723

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.and, [3, 7]⟩,
    ⟨GateOp.or, [6, 8]⟩,
    ⟨GateOp.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_145723

open PEqualNP.Outside.L_meta_145723 in
theorem PEqualNP.Outside.L_meta_145723 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1248923528737001983 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide
  · decide +kernel
