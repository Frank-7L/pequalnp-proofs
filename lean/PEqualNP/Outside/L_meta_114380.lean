import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_114380 :
    PEqualNP.MetaComplexity.HasCircuitSize 7
      (fun x : Fin 7 → Bool =>
        (340277170583424297608986083653184389120 : ℕ).testBit
          (PEqualNP.MetaComplexity.tableIndex x)) 13 := by
  refine ⟨{ gates := [{ op := .and, inputs := [0, 5] },
                       { op := .or, inputs := [2, 3] },
                       { op := .or, inputs := [8, 7] },
                       { op := .and, inputs := [4, 9] },
                       { op := .or, inputs := [1, 3] },
                       { op := .and, inputs := [5, 11] },
                       { op := .or, inputs := [10, 12] },
                       { op := .and, inputs := [6, 13] },
                       { op := .and, inputs := [1, 2] },
                       { op := .and, inputs := [15, 3] },
                       { op := .and, inputs := [16, 4] },
                       { op := .and, inputs := [17, 5] },
                       { op := .or, inputs := [14, 18] }], output := 19 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
