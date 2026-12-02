import PEqualNP.Defs
import Mathlib.Data.ZMod.Basic

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_5070 : ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 5, 7, 8, 10, 12, 16, 18, 20, 24, 25, 26, 28, 29, 32, 33, 34, 36, 37, 39, 40, 42, 44, 48, 50, 52, 56, 58, 60, 67, 69, 71, 75, 77, 79, 83, 85, 87, 88, 90, 91, 93, 94, 95, 98, 99, 101, 102, 103, 107, 109, 111, 115, 117, 119, 120, 122, 123, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 2 rel) := by
  intro h
  have hx := Finset.ext_iff.mp h ![true, true, false, false, false, false, false]
  refine absurd (hx.mpr ?_) (by decide +kernel)
  refine (@Finset.mem_filter _ _ (fun y => Classical.propDecidable _) _ _).mpr ⟨Finset.mem_univ _, fun p => if (∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 0 then (1 : ZMod 2) else if (∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 1 then (1 : ZMod 2) else if (∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 2 then (1 : ZMod 2) else 0, ?_⟩
  decide +kernel
