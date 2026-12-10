module

public import HexD3Lib.Defs

@[expose] public section

namespace HexD3

-- A3
theorem small_candidates :
    xMinus 2 = 3 ∧ xMinus 3 = 5 ∧ typeII 2 3 = 6 ∧ typeII 3 5 = 8 := by
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have hl : (5 : ℝ) / 3 < Real.sqrt 3 := by nlinarith
  have hu : Real.sqrt 3 < (7 : ℝ) / 4 := by nlinarith
  have h2 : xMinus 2 = 3 := by
    unfold xMinus
    apply Int.floor_eq_iff.mpr
    constructor <;> norm_num <;> nlinarith
  have h3 : xMinus 3 = 5 := by
    unfold xMinus
    apply Int.floor_eq_iff.mpr
    constructor <;> norm_num <;> nlinarith
  refine ⟨h2, h3, ?_, ?_⟩ <;> norm_num [typeII, gamma, rho, err]

end HexD3
