import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_5188 : (¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 5, 9, 11, 13, 15, 17, 21, 25, 27, 29, 31, 34, 42, 46, 50, 58, 62, 65, 69, 77, 81, 85, 93, 96, 98, 100, 102, 106, 110, 112, 114, 116, 118, 122, 126} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 4 rel)) := by
  intro h
  simp only at h
  set rel : Finset (Fin 7 → Bool) := Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 5, 9, 11, 13, 15, 17, 21, 25, 27, 29, 31, 34, 42, 46, 50, 58, 62, 65, 69, 77, 81, 85, 93, 96, 98, 100, 102, 106, 110, 112, 114, 116, 118, 122, 126} : Finset Nat) ↔ (0 : Nat) = 1)) with hrel
  let v3 : Fin 7 → Bool := ![true, true, false, false, false, false, false]
  let v2 : Fin 7 → Bool := ![false, true, false, false, false, false, false]
  let v0 : Fin 7 → Bool := ![false, false, false, false, false, false, false]
  let x : Fin 7 → Bool := ![true, false, false, false, false, false, false]
  have h3 : v3 ∈ rel := by rw [hrel, Finset.mem_filter]; decide
  have h2 : v2 ∈ rel := by rw [hrel, Finset.mem_filter]; decide
  have h0 : v0 ∈ rel := by rw [hrel, Finset.mem_filter]; decide
  have hx : x ∉ rel := by rw [hrel, Finset.mem_filter]; decide
  apply hx
  rw [h, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  refine ⟨fun p => (if v3 = p then (1 : ZMod 4) else 0) + (if v2 = p then (-1 : ZMod 4) else 0)
      + (if v0 = p then (1 : ZMod 4) else 0), ?_, ?_⟩
  · simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, h3, h2, h0, ite_true]
    decide
  · intro i
    simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, h3, h2, h0,
      ite_true]
    fin_cases i <;> decide
