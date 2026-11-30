import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_115519 :
    PEqualNP.MetaComplexity.HasCircuitSize 7
      (fun x : Fin 7 → Bool =>
        (340282366920938458759381685141887778816 : ℕ).testBit
          (PEqualNP.MetaComplexity.tableIndex x)) 9 := by
  refine ⟨{ gates := [{ op := .and, inputs := [0, 3] },
                       { op := .or, inputs := [1, 2] },
                       { op := .or, inputs := [8, 7] },
                       { op := .and, inputs := [4, 5] },
                       { op := .and, inputs := [10, 9] },
                       { op := .or, inputs := [3, 4] },
                       { op := .or, inputs := [12, 5] },
                       { op := .and, inputs := [6, 13] },
                       { op := .or, inputs := [11, 14] }], output := 15 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
