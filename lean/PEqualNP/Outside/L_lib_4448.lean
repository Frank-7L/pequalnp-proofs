import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_4448 : (¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 4 → Bool) → (Fin 4 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 4 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 4 → Bool) → Finset (Fin 4 → Bool) := fun k R =>
  @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 6, 9, 13, 14, 15} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 3 rel)) := by
  intro h
  dsimp only at h
  have hx : (![true, true, false, false] : Fin 4 → Bool) ∉
      Finset.univ.filter (fun p : Fin 4 → Bool => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 6, 9, 13, 14, 15} : Finset Nat) ↔ (1 : Nat) = 1)) := by
    decide +kernel
  apply hx
  rw [h]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun p =>
    if p = ![true, false, false, false] then 1 else if p = ![false, true, false, false] then 1
    else if p = ![false, false, false, false] then 2 else 0, ?_, ?_⟩
  · decide +kernel
  · intro i; fin_cases i <;> decide +kernel
