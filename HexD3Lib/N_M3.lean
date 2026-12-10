module

public import HexD3Lib.Defs
public import HexD3Lib.N_G12
public import HexD3Lib.N_C3
public import HexD3Lib.N_C4
public import HexD3Lib.N_Y2
public import HexD3Lib.N_T4
public import HexD3Lib.N_F2
public import HexD3Lib.N_A1
public import HexD3Lib.N_A2

@[expose] public section

namespace HexD3

lemma aux_M3_cap {n : ℤ} (hn : 4 ≤ n) {P : Fin 3 → Piece}
    (hp : IsPartition n P) (hd : (defect P : ℚ) < 9 * (n : ℚ) / 2)
    {s : ℤ} (hl : -n < s) (hr : s < n) (i : Fin 3) (hc : CapAt n (P i) s) :
    0 < s ∧ (2 * n - s = xMinus n ∨ 2 * n - s = xPlus n) := by
  have hnq : (4 : ℚ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < n := by omega
  have hm := spread_mean_lower hn0 hp i
  have hs : 0 < s := by
    by_contra hns
    have ha := (cap_areas hl hr hc).1 (by omega)
    have haq : (3 : ℚ) * (n : ℚ)^2 ≤ (area (P i) : ℚ) := by exact_mod_cast ha
    have hn2 : (3 : ℚ) * n ≤ (n : ℚ)^2 := by nlinarith
    have habs := le_abs_self ((area (P i) : ℚ) - 2 * (n : ℚ)^2)
    nlinarith
  refine ⟨hs, ?_⟩
  by_contra hcand
  push_neg at hcand
  have hx : n < 2 * n - s := by omega
  have hxn : 2 * n - s < 2 * n := by omega
  have he := noncandidate_error hn hx hxn hcand.1 hcand.2
  have heq : (3 : ℚ) * n ≤ (|err n (2*n-s)| : ℤ) := by exact_mod_cast he
  have ha := (cap_areas hl hr hc).2 (by omega)
  have haq : (area (P i) : ℚ) = ((2*n-s)^2 - n^2 : ℤ) := by exact_mod_cast ha
  have habs : |(area (P i) : ℚ) - 2 * (n : ℚ)^2| = ((|err n (2*n-s)| : ℤ) : ℚ) := by
    rw [Int.cast_abs]
    congr 1
    push_cast at *
    simp only [err] 
    push_cast
    nlinarith [haq]
  rw [habs] at hm
  nlinarith

lemma aux_M3_typeI_comm (n x y : ℤ) : typeI n x y = typeI n y x := by
  simp only [typeI, spread, max_comm (x ^ 2 - n ^ 2) (y ^ 2 - n ^ 2),
    min_comm (x ^ 2 - n ^ 2) (y ^ 2 - n ^ 2)]
  ring_nf

-- M3
theorem target_lower_large {n : ℤ} (hn : 4 ≤ n) {P : Fin 3 → Piece} (h : Admissible n P) :
    targetValue n ≤ (defect P : ℚ) := by
  classical
  have hn0 : 0 < n := by omega
  have hnq : (4 : ℚ) ≤ n := by exact_mod_cast hn
  have hsmall := candidate_small hn
  have htarget : targetValue n = min (min (typeII n (xMinus n)) (typeII n (xPlus n)))
      (typeI n (xMinus n) (xPlus n)) := by simp [targetValue, hn]
  by_cases hd : 9 * (n : ℚ) / 2 ≤ (defect P : ℚ)
  · rw [htarget]; exact le_trans (le_trans (min_le_left _ _) (le_of_lt hsmall)) hd
  have hdl : (defect P : ℚ) < 9 * (n : ℚ) / 2 := lt_of_not_ge hd
  rcases partition_classification h.1 with hf | ht | hy
  · rcases hf with ⟨s, u, hf⟩
    obtain ⟨sl, sr, ul, ur, σ, hs, hu⟩ := hf
    have hfc : FullChords n P s u := ⟨sl, sr, ul, ur, σ, hs, hu⟩
    have cs := (aux_M3_cap hn h.1 hdl sl sr (σ 0) hs).2
    have cu := (aux_M3_cap hn h.1 hdl ul ur (σ 1) hu).2
    have hne := distinct_full_chords h hfc
    have cr := candidate_range hn
    rcases cs with cs | cs <;> rcases cu with cu | cu
    · omega
    · have he := full_chords_defect h.1 (show n < 2*n-s by omega) (show 2*n-s < 2*n by have := (aux_M3_cap hn h.1 hdl sl sr (σ 0) hs).1; omega) (show n < 2*n-u by omega) (show 2*n-u < 2*n by have := (aux_M3_cap hn h.1 hdl ul ur (σ 1) hu).1; omega) (show FullChords n P (2*n-(2*n-s)) (2*n-(2*n-u)) by simpa using hfc)
      rw [cs, cu] at he
      rw [htarget, he]; exact min_le_right _ _
    · have he := full_chords_defect h.1 (show n < 2*n-s by omega) (show 2*n-s < 2*n by have := (aux_M3_cap hn h.1 hdl sl sr (σ 0) hs).1; omega) (show n < 2*n-u by omega) (show 2*n-u < 2*n by have := (aux_M3_cap hn h.1 hdl ul ur (σ 1) hu).1; omega) (show FullChords n P (2*n-(2*n-s)) (2*n-(2*n-u)) by simpa using hfc)
      rw [cs, cu, aux_M3_typeI_comm] at he
      rw [htarget, he]; exact min_le_right _ _
    · omega
  · rcases ht with ⟨s, t, ht⟩
    obtain ⟨hsabs, htabs, hstabs, g, σ, hform⟩ := ht
    have htf : TForm n P s t := ⟨hsabs, htabs, hstabs, g, σ, hform⟩
    have sl : -n < s := (abs_lt.mp hsabs).1
    have sr : s < n := (abs_lt.mp hsabs).2
    have hc : CapAt n (P (σ 0)) s := ⟨g, by simpa [tBounds] using hform 0⟩
    have cs := aux_M3_cap hn h.1 hdl sl sr (σ 0) hc
    have he := t_relaxed_lower h.1 (show n < 2*n-s by omega) (show 2*n-s < 2*n by omega)
      (show TForm n P (2*n-(2*n-s)) t by simpa using htf)
    rw [htarget]
    rcases cs.2 with cs | cs <;> rw [cs] at he
    · exact le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) he
    · exact le_trans (le_trans (min_le_left _ _) (min_le_right _ _)) he
  · rcases hy with ⟨a, b, hy⟩
    have hne : a ≠ 0 ∨ b ≠ 0 := by
      by_contra hh
      push_neg at hh
      rcases hh with ⟨rfl, rfl⟩
      obtain ⟨i, j, hij, hc⟩ := y_center_congruent hy
      exact h.2 hij hc
    have hg := y_gap_lower h.1 hy hne
    have hgq : (6 : ℚ) * n - 3 ≤ (defect P : ℚ) := by exact_mod_cast hg
    nlinarith

end HexD3
