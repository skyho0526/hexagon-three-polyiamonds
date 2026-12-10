module

public import HexD3Lib.Defs
public import HexD3Lib.N_G12
public import HexD3Lib.N_C3
public import HexD3Lib.N_C4
public import HexD3Lib.N_Y2
public import HexD3Lib.N_T4
public import HexD3Lib.N_F2
public import HexD3Lib.N_A3

@[expose] public section

namespace HexD3

lemma aux_M4_cap {n s : ℤ} {P : Fin 3 → Piece} (hn : 2 ≤ n) (hn4 : n < 4)
    (h : IsPartition n P) (i : Fin 3) (hs : -n < s) (hsn : s < n)
    (hc : CapAt n (P i) s) (hd : (defect P : ℚ) < targetValue n) : s = 1 := by
  have ha := cap_areas hs hsn hc
  have hm := spread_mean_lower (by omega : 0 < n) h i
  have hcases : n = 2 ∨ n = 3 := by omega
  rcases hcases with rfl | rfl <;>
    simp only [targetValue, show ¬(4 : ℤ) ≤ 2 by omega, show ¬(4 : ℤ) ≤ 3 by omega,
      ite_false, small_candidates.1, small_candidates.2.1,
      small_candidates.2.2.1, small_candidates.2.2.2] at hd
  all_goals interval_cases s <;> norm_num at ha hm hd ⊢
  all_goals first
    | (have han : 12 ≤ area (P i) := by omega
       have haq : (12 : ℚ) ≤ (area (P i) : ℚ) := by exact_mod_cast han
       have hdq : (defect P : ℚ) < 6 := by exact_mod_cast hd
       rw [abs_of_nonneg (by linarith)] at hm
       linarith)
    | (have han : 27 ≤ area (P i) := by omega
       have haq : (27 : ℚ) ≤ (area (P i) : ℚ) := by exact_mod_cast han
       have hdq : (defect P : ℚ) < 8 := by exact_mod_cast hd
       rw [abs_of_nonneg (by linarith)] at hm
       linarith)
    | (have han : area (P i) = 7 := by omega
       have haq : (area (P i) : ℚ) = 7 := by exact_mod_cast han
       have hdq : (defect P : ℚ) < 8 := by exact_mod_cast hd
       rw [abs_of_nonpos (by linarith)] at hm
       linarith)


-- M4
theorem target_lower_small {n : ℤ} (hn : 2 ≤ n) (hn4 : n < 4)
    {P : Fin 3 → Piece} (h : Admissible n P) : targetValue n ≤ (defect P : ℚ) := by
  by_contra hd
  have hd : (defect P : ℚ) < targetValue n := lt_of_not_ge hd
  rcases partition_classification h.1 with ⟨s, u, hf⟩ | ⟨s, t, ht⟩ | ⟨a, b, hy⟩
  · obtain ⟨hs, hsn, hu, hun, σ, hc, hcu⟩ := hf
    have hs' := aux_M4_cap hn hn4 h.1 (σ 0) hs hsn hc hd
    have hu' := aux_M4_cap hn hn4 h.1 (σ 1) hu hun hcu hd
    exact (distinct_full_chords h ⟨hs, hsn, hu, hun, σ, hc, hcu⟩) (hs'.trans hu'.symm)
  · obtain ⟨hs, ht', hst, g, σ, hg⟩ := ht
    have hslo : -n < s := (abs_lt.mp hs).1
    have hshi : s < n := (abs_lt.mp hs).2
    have hc : CapAt n (P (σ 0)) s := ⟨g, by simpa [tBounds] using hg 0⟩
    have hs' := aux_M4_cap hn hn4 h.1 (σ 0) hslo hshi hc hd
    have hx : n < 2 * n - 1 := by omega
    have hxn : 2 * n - 1 < 2 * n := by omega
    have hform : TForm n P (2 * n - (2 * n - 1)) t := by simpa [show 2 * n - (2 * n - 1) = s by omega] using (show TForm n P s t from ⟨hs, ht', hst, g, σ, hg⟩)
    have hl := t_relaxed_lower h.1 hx hxn hform
    have hcases : n = 2 ∨ n = 3 := by omega
    rcases hcases with rfl | rfl <;> simp [targetValue, small_candidates] at hd hl <;> linarith
  · by_cases hz : a = 0 ∧ b = 0
    · rcases hz with ⟨rfl, rfl⟩
      obtain ⟨i, j, hij, hc⟩ := y_center_congruent hy
      exact h.2 hij hc
    · have hne : a ≠ 0 ∨ b ≠ 0 := by tauto
      have hl := y_gap_lower h.1 hy hne
      have hlq : ((6 * n - 3 : ℤ) : ℚ) ≤ (defect P : ℚ) := by exact_mod_cast hl
      have hcases : n = 2 ∨ n = 3 := by omega
      rcases hcases with rfl | rfl <;> simp [targetValue, small_candidates] at hd hlq <;> linarith

end HexD3
