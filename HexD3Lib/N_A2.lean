module

public import HexD3Lib.Defs
public import HexD3Lib.N_A1
public import HexD3Lib.N_T3

@[expose] public section

namespace HexD3

lemma aux_A2_small {n x : ℤ} (hn : 4 ≤ n) (hxn : x < 2*n) (h3 : 3*n ≤ 2*x)
    (he : |err n x| < 2*n) : typeII n x < 9 * (n : ℚ) / 2 := by
  have hr := rho_nearest n x
  have hg : 0 ≤ gamma n x := by unfold gamma; omega
  have hd : gamma n x * rho n x ≤ 3*n := by
    have h := mul_nonneg hg (show 0 ≤ 2 - rho n x by omega)
    unfold gamma at *
    nlinarith
  have hdq : ((gamma n x * rho n x : ℤ) : ℚ) ≤ 3 * (n : ℚ) := by exact_mod_cast hd
  have heq : ((|err n x| : ℤ) : ℚ) < 2 * (n : ℚ) := by exact_mod_cast he
  have hnq : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  unfold typeII
  apply max_lt
  · linarith
  · linarith

theorem candidate_small {n : ℤ} (hn : 4 ≤ n) :
    min (typeII n (xMinus n)) (typeII n (xPlus n)) < 9 * (n : ℚ) / 2 := by
  obtain ⟨hlo, hlt, hhi, h3⟩ := candidate_range hn
  obtain ⟨he0, he1⟩ := candidate_error_signs hn
  have hp : xPlus n = xMinus n + 1 := rfl
  have hs : |err n (xMinus n)| + |err n (xPlus n)| < 4*n := by
    rw [abs_of_neg he0, abs_of_pos he1]
    unfold err at *
    nlinarith
  have hc : |err n (xMinus n)| < 2*n ∨ |err n (xPlus n)| < 2*n := by omega
  rcases hc with hc | hc
  · exact lt_of_le_of_lt (min_le_left _ _) (aux_A2_small hn (by omega) h3 hc)
  · exact lt_of_le_of_lt (min_le_right _ _) (aux_A2_small hn hhi (by omega) hc)

theorem noncandidate_error {n x : ℤ} (hn : 4 ≤ n) (hx : n < x) (hxn : x < 2 * n)
    (hlo : x ≠ xMinus n) (hhi : x ≠ xPlus n) : 3 * n ≤ |err n x| := by
  obtain ⟨hlo', hlt, hhi', h3⟩ := candidate_range hn
  obtain ⟨he0, he1⟩ := candidate_error_signs hn
  have hp : xPlus n = xMinus n + 1 := rfl
  have hd : x ≤ xMinus n - 1 ∨ xPlus n + 1 ≤ x := by omega
  rcases hd with hd | hd
  · have hs : x^2 ≤ (xMinus n - 1)^2 := by nlinarith [sq_nonneg (xMinus n - 1 - x)]
    have he : 3*n ≤ -err n x := by unfold err at *; nlinarith
    exact le_trans he (neg_le_abs _)
  · have hs : (xPlus n + 1)^2 ≤ x^2 := by nlinarith [sq_nonneg (x - (xPlus n + 1))]
    have he : 3*n ≤ err n x := by unfold err at *; nlinarith
    exact le_trans he (le_abs_self _)

end HexD3
