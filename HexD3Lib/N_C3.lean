module

public import HexD3Lib.Defs
public import HexD3Lib.N_G2
public import HexD3Lib.N_G3
public import HexD3Lib.N_S3
public import HexD3Lib.N_C2

@[expose] public section

namespace HexD3

lemma aux_C3_interior {n s : ℤ} (hl : -n < s) (hr : s < n) :
    (interior (capBounds n s).toRegion).Nonempty := by
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hl' : (-n : ℝ) < s := by exact_mod_cast hl
  have hr' : (s : ℝ) < n := by exact_mod_cast hr
  rw [gridBounds_interior]
  refine ⟨(((s : ℝ) + n) / 2, 0), ?_⟩
  simp only [Set.mem_ofPred_eq, capBounds, hexBounds, Int.cast_neg]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

lemma aux_C3_area {n s : ℤ} {S : Piece} (hl : -n < s) (hr : s < n)
    (h : CapAt n S s) : area S = area (cellsInBounds (capBounds n s)) := by
  obtain ⟨g, hg⟩ := h
  apply area_of_frame_image
  rw [cellsInBounds_region (aux_C3_interior hl hr)]
  exact hg

theorem total_area {n : ℤ} (hn : 0 < n) {P : Fin 3 → Piece} (h : IsPartition n P) :
    (area (P 0) : ℤ) + (area (P 1) : ℤ) + (area (P 2) : ℤ) = 6 * n ^ 2 := by
  obtain ⟨hd, hu⟩ := partition_cells h
  have hc := Finset.card_biUnion (s := Finset.univ) (t := P) (by
    intro i hi j hj hij
    exact hd hij)
  rw [hu] at hc
  have hc' : area (cellsInBounds (hexBounds n)) = area (P 0) + area (P 1) + area (P 2) := by
    simpa [area, Fin.sum_univ_succ, Nat.add_assoc] using hc
  have hn' := hex_cell_count hn
  rw [hc'] at hn'
  push_cast at hn'
  exact hn'

theorem cap_areas {n s : ℤ} {S : Piece} (hl : -n < s) (hr : s < n) (h : CapAt n S s) :
    (s ≤ 0 → 3 * n ^ 2 ≤ (area S : ℤ)) ∧
    (0 ≤ s → (area S : ℤ) = (2 * n - s) ^ 2 - n ^ 2) := by
  have ha := aux_C3_area hl hr h
  constructor
  · intro hs
    have hn : 0 < n := by omega
    have hsub : cellsInBounds (capBounds n 0) ⊆ cellsInBounds (capBounds n s) := by
      intro c hc
      apply mem_cellsInBounds_iff.mpr
      have hc' := mem_cellsInBounds_iff.mp hc
      intro p hp
      have hp' := hc' hp
      simp only [GridBounds.toRegion, Set.mem_ofPred_eq, capBounds, hexBounds,
        Int.cast_neg, Int.cast_zero] at hp' ⊢
      have hs' : (s : ℝ) ≤ 0 := by exact_mod_cast hs
      rcases hp' with ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨le_trans hs' h1, h2, h3, h4, h5, h6⟩
    have hcard := Finset.card_le_card hsub
    have hc := cap_nonneg_count (n := n) (s := 0) (by omega) hn
    have hcard' : (area (cellsInBounds (capBounds n 0)) : ℤ) ≤
        (area (cellsInBounds (capBounds n s)) : ℤ) := by
      exact_mod_cast hcard
    rw [ha]
    nlinarith
  · intro hs
    rw [ha]
    exact cap_nonneg_count hs hr

end HexD3
