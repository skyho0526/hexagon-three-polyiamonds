module

public import HexD3Lib.Defs
public import HexD3Lib.N_A1
public import HexD3Lib.N_A3
public import HexD3Lib.N_T4
public import HexD3Lib.N_T5
public import HexD3Lib.N_F1
public import HexD3Lib.N_F2
public import HexD3Lib.N_F3

@[expose] public section

namespace HexD3

lemma aux_M2_t {n x : ℤ} (hx : n < x) (hxn : x < 2 * n) :
    ∃ P : Fin 3 → Piece, Admissible n P ∧ (defect P : ℚ) = typeII n x := by
  exact ⟨_, t_best_admissible hx hxn, t_best_defect hx hxn⟩

lemma aux_M2_parallel {n x y : ℤ} (hx : n < x) (hxn : x < 2 * n)
    (hy : n < y) (hyn : y < 2 * n) (hne : x ≠ y) :
    ∃ P : Fin 3 → Piece, Admissible n P ∧ (defect P : ℚ) = typeI n x y := by
  obtain ⟨hp, hf⟩ := parallel_partition hx hxn hy hyn
  exact ⟨_, parallel_admissible hx hxn hy hyn hne,
    full_chords_defect hp hx hxn hy hyn hf⟩

-- M2
theorem target_witness {n : ℤ} (hn : 2 ≤ n) :
    ∃ P : Fin 3 → Piece, Admissible n P ∧ (defect P : ℚ) = targetValue n := by
  by_cases h : 4 ≤ n
  · obtain ⟨hm, hmp, hp, _⟩ := candidate_range h
    have hmx : xMinus n < 2 * n := lt_trans hmp hp
    have hpx : n < xPlus n := lt_trans hm hmp
    have hne : xMinus n ≠ xPlus n := ne_of_lt hmp
    unfold targetValue
    simp only [h, ↓reduceIte]
    rcases min_choice (min (typeII n (xMinus n)) (typeII n (xPlus n)))
        (typeI n (xMinus n) (xPlus n)) with ha | ha
    · rw [ha]
      rcases min_choice (typeII n (xMinus n)) (typeII n (xPlus n)) with hb | hb
      · rw [hb]
        exact aux_M2_t hm hmx
      · rw [hb]
        exact aux_M2_t hpx hp
    · rw [ha]
      exact aux_M2_parallel hm hmx hpx hp hne
  · have hnsmall : n = 2 ∨ n = 3 := by omega
    rcases hnsmall with rfl | rfl
    · have hx : (2 : ℤ) < xMinus 2 := by rw [small_candidates.1]; norm_num
      have hxn : xMinus 2 < 2 * (2 : ℤ) := by rw [small_candidates.1]; norm_num
      simpa [targetValue] using aux_M2_t hx hxn
    · have hx : (3 : ℤ) < xMinus 3 := by rw [small_candidates.2.1]; norm_num
      have hxn : xMinus 3 < 2 * (3 : ℤ) := by rw [small_candidates.2.1]; norm_num
      simpa [targetValue] using aux_M2_t hx hxn

end HexD3
