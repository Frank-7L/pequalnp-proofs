import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5192_aux

def pA : Fin 7 → Bool := ![true, false, true, false, false, false, false]
def pB : Fin 7 → Bool := ![false, false, true, false, false, false, false]
def pZ : Fin 7 → Bool := ![false, false, false, false, false, false, false]
def pX : Fin 7 → Bool := ![true, false, false, false, false, false, false]

end PEqualNP.Outside.L_lib_5192_aux

open PEqualNP.Outside.L_lib_5192_aux

theorem PEqualNP.Outside.L_lib_5192 : (¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 7, 9, 11, 13, 15, 20, 25, 27, 33, 35, 41, 43, 48, 52, 56, 60, 67, 71, 75, 79, 84, 86, 92, 94, 100, 102, 107, 112, 114, 116, 118, 120, 124, 126} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 3 rel)) := by
  intro h
  dsimp only at h
  generalize hR : Finset.univ.filter (fun p : Fin 7 → Bool => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 7, 9, 11, 13, 15, 20, 25, 27, 33, 35, 41, 43, 48, 52, 56, 60, 67, 71, 75, 79, 84, 86, 92, 94, 100, 102, 107, 112, 114, 116, 118, 120, 124, 126} : Finset Nat) ↔ (0 : Nat) = 1)) = R at h
  have hA : pA ∈ R := by rw [← hR]; decide
  have hB : pB ∈ R := by rw [← hR]; decide
  have hZ : pZ ∈ R := by rw [← hR]; decide
  have hX : pX ∉ R := by rw [← hR]; decide
  apply hX
  refine (Finset.ext_iff.mp h pX).mpr ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun p => (if pA = p then (1 : ZMod 3) else 0) + (if pB = p then 2 else 0) + (if pZ = p then 1 else 0), ?_, ?_⟩
  · simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, hA, hB, hZ, ite_true]
    decide
  · intro i
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, hA, hB, hZ, ite_true]
    fin_cases i <;> decide
