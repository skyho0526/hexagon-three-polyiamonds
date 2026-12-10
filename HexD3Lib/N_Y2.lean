module

public import HexD3Lib.Defs
public import HexD3Lib.N_S2
public import HexD3Lib.N_Y1

@[expose] public section

namespace HexD3

lemma aux_Y2_rotation (n : ℤ) :
    frame (⟨2, by decide⟩, false) '' (yBounds n 0 0 0).toRegion =
      (yBounds n 0 0 1).toRegion := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    simp only [GridBounds.toRegion, yBounds, hexBounds, Matrix.cons_val_zero,
      Matrix.cons_val_one, Int.cast_zero, Int.cast_neg, Int.cast_add] at hq ⊢
    simp [frame, rotate60, Function.iterate_succ_apply] at *
    rcases hq with ⟨h1,h2,h3,h4,h5,h6⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · intro hp
    refine ⟨(p.2, -p.1-p.2), ?_, ?_⟩
    · simp only [GridBounds.toRegion, yBounds, hexBounds, Matrix.cons_val_zero,
        Matrix.cons_val_one, Int.cast_zero, Int.cast_neg, Int.cast_add] at hp ⊢
      rcases hp with ⟨h1,h2,h3,h4,h5,h6⟩
      simp only [Set.mem_ofPred_eq]
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · simp [frame, rotate60, Function.iterate_succ_apply]

theorem y_center_congruent {n : ℤ} {P : Fin 3 → Piece} (hy : YForm n P 0 0) :
    ∃ i j : Fin 3, i ≠ j ∧ Congruent (P i) (P j) := by
  rcases hy with ⟨_, _, _, g, σ, hg⟩
  obtain ⟨fg, hfg⟩ := frame_isometries g
  obtain ⟨fr, hfr⟩ := frame_isometries (⟨2, by decide⟩, false)
  refine ⟨σ 0, σ 1, fun he => by have := σ.injective he; contradiction, ?_⟩
  refine ⟨fg.symm.trans (fr.trans fg), ?_⟩
  rw [hg 0, hg 1]
  ext x
  simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
    refine ⟨frame g (frame (⟨2, by decide⟩, false) p), ⟨_, ?_, rfl⟩, ?_⟩
    · rw [← aux_Y2_rotation n]
      exact ⟨p, hp, rfl⟩
    · have hf : fg.symm (toPlane (frame g p)) = toPlane p := by
        rw [← hfg p, IsometryEquiv.symm_apply_apply]
      simp only [IsometryEquiv.trans_apply, hf, hfr, hfg]
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    rw [← aux_Y2_rotation n] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    refine ⟨toPlane (frame g p), ⟨frame g p, ⟨p, hp, rfl⟩, rfl⟩, ?_⟩
    have hf : fg.symm (toPlane (frame g p)) = toPlane p := by
      rw [← hfg p, IsometryEquiv.symm_apply_apply]
    simp only [IsometryEquiv.trans_apply, hf, hfr, hfg]

theorem y_gap_lower {n a b : ℤ} {P : Fin 3 → Piece} (h : IsPartition n P)
    (hy : YForm n P a b) (hne : a ≠ 0 ∨ b ≠ 0) : 6 * n - 3 ≤ (defect P : ℤ) := by
  obtain ⟨σ, hs⟩ := y_areas h hy
  obtain ⟨ha,hb,hab, _⟩ := hy
  have h0 := hs 0
  have h1 := hs 1
  have h2 := hs 2
  simp [yArea] at h0 h1 h2
  have hd : (area (P (σ 2)) : ℤ) - (area (P (σ 1)) : ℤ) ≤ (defect P : ℤ) := by
    unfold defect spread
    have hm : area (P (σ 2)) ≤ max (max (area (P 0)) (area (P 1))) (area (P 2)) := by
      generalize σ 2 = i
      fin_cases i
      · exact le_trans (le_max_left _ _) (le_max_left _ _)
      · exact le_trans (le_max_right _ _) (le_max_left _ _)
      · exact le_max_right _ _
    have hl : min (min (area (P 0)) (area (P 1))) (area (P 2)) ≤ area (P (σ 1)) := by
      generalize σ 1 = i
      fin_cases i
      · exact le_trans (min_le_left _ _) (min_le_left _ _)
      · exact le_trans (min_le_left _ _) (min_le_right _ _)
      · exact min_le_right _ _
    have hminmax : min (min (area (P 0)) (area (P 1))) (area (P 2)) ≤ max (max (area (P 0)) (area (P 1))) (area (P 2)) := le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) (le_trans (le_max_left _ _) (le_max_left _ _))
    rw [Int.ofNat_sub hminmax]
    omega
  have hr : 1 ≤ a + b := by omega
  have hn : a + b + 1 ≤ n := by omega
  have hprod : 0 ≤ (a + b - 1) * (2 * n - (a + b) - 1) := mul_nonneg (by omega) (by omega)
  have hab2 : 0 ≤ a * b := mul_nonneg ha hb
  nlinarith [sq_nonneg a, sq_nonneg b]

end HexD3
