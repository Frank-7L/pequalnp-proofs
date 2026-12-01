import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_115586
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def C : Circuit := ⟨[
  ⟨.and,[0,5]⟩,
  ⟨.and,[3,2]⟩,
  ⟨.and,[1,4]⟩,
  ⟨.and,[6,7]⟩,
  ⟨.or,[6,7]⟩,
  ⟨.and,[8,10]⟩,
  ⟨.or,[9,11]⟩,
  ⟨.and,[0,1]⟩,
  ⟨.and,[13,3]⟩
],12⟩
theorem fan : FanInTwo C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem reads : ∀ (k : ℕ) (g : Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k := by
  intro k g hg a ha
  have hk : k < 9 := by
    by_contra h
    have h' : 9 ≤ k := by omega
    have hn : C.gates[k]? = none := by simp [C, List.getElem?_eq_none, h']
    rw [hn] at hg
    contradiction
  interval_cases k <;> simp [C] at hg <;> subst g <;> simp_all <;> omega
theorem eval_h : ∀ x : Fin 6 → Bool,
    (C.wires (List.ofFn x)).getD 12 false = ((x 0 && x 3 && x 5 && x 2) || (x 0 && x 4 && x 5 && x 1) || (x 1 && x 3 && x 4 && x 2)) := by decide +kernel
theorem eval_t : ∀ x : Fin 6 → Bool,
    (C.wires (List.ofFn x)).getD 14 false = ((x 0 && x 3 && x 1)) := by decide +kernel
end PEqualNP.Outside.L_meta_115586
theorem PEqualNP.Outside.L_meta_115586 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 9 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = ((x 0 && x 3 && x 5 && x 2) || (x 0 && x 4 && x 5 && x 1) || (x 1 && x 3 && x 4 && x 2))) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = ((x 0 && x 3 && x 1))) :=
  ⟨PEqualNP.Outside.L_meta_115586.C, PEqualNP.Outside.L_meta_115586.fan,
   by decide, PEqualNP.Outside.L_meta_115586.reads, 12, 14,
   PEqualNP.Outside.L_meta_115586.eval_h, PEqualNP.Outside.L_meta_115586.eval_t⟩
