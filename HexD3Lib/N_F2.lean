module

public import HexD3Lib.Defs
public import HexD3Lib.N_C3
public import HexD3Lib.N_C4
public import HexD3Lib.N_S3

@[expose] public section

namespace HexD3

lemma aux_F2_perm_spread (P : Fin 3 → Piece) (σ : Equiv.Perm (Fin 3)) :
    (defect P : ℤ) = spread (area (P (σ 0)) : ℤ) (area (P (σ 1)) : ℤ)
      (area (P (σ 2)) : ℤ) := by
  have hs : defect P = spread (area (P (σ 0))) (area (P (σ 1))) (area (P (σ 2))) := by
    have hp : Function.Injective σ := σ.injective
    have h01 : σ 0 ≠ σ 1 := hp.ne (by decide)
    have h02 : σ 0 ≠ σ 2 := hp.ne (by decide)
    have h12 : σ 1 ≠ σ 2 := hp.ne (by decide)
    generalize h0 : σ 0 = a at *
    generalize h1 : σ 1 = b at *
    generalize h2 : σ 2 = c at *
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp_all [defect, spread] <;> congr 1 <;>
      (try simp only [max_assoc, max_left_comm, max_comm, min_assoc, min_left_comm, min_comm]) <;>
      first | exact max_left_comm _ _ _ | exact min_left_comm _ _ _
  have hle : min (min (area (P (σ 0))) (area (P (σ 1)))) (area (P (σ 2))) ≤
      max (max (area (P (σ 0))) (area (P (σ 1)))) (area (P (σ 2))) := by
    exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  rw [hs]
  simp [spread, Nat.cast_sub hle, Nat.cast_max, Nat.cast_min]

theorem full_chords_defect {n x y : ℤ} {P : Fin 3 → Piece} (h : IsPartition n P)
    (hx : n < x) (hxn : x < 2 * n) (hy : n < y) (hyn : y < 2 * n)
    (hf : FullChords n P (2 * n - x) (2 * n - y)) : (defect P : ℚ) = typeI n x y := by
  obtain ⟨_, _, _, _, σ, hs, hu⟩ := hf
  have hn : 0 < n := by omega
  have ha := (cap_areas (n := n) (s := 2 * n - x) (by omega) (by omega) hs).2 (by omega)
  have hb := (cap_areas (n := n) (s := 2 * n - y) (by omega) (by omega) hu).2 (by omega)
  have ha' : (area (P (σ 0)) : ℤ) = x ^ 2 - n ^ 2 := by nlinarith [ha]
  have hb' : (area (P (σ 1)) : ℤ) = y ^ 2 - n ^ 2 := by nlinarith [hb]
  have hsum : (area (P (σ 0)) : ℤ) + (area (P (σ 1)) : ℤ) +
      (area (P (σ 2)) : ℤ) = 6 * n ^ 2 := by
    have ht := total_area hn h
    have hp : Function.Injective σ := σ.injective
    have h01 : σ 0 ≠ σ 1 := hp.ne (by decide)
    have h02 : σ 0 ≠ σ 2 := hp.ne (by decide)
    have h12 : σ 1 ≠ σ 2 := hp.ne (by decide)
    generalize h0 : σ 0 = a at *
    generalize h1 : σ 1 = b at *
    generalize h2 : σ 2 = c at *
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp_all <;> omega
  have hc : (area (P (σ 2)) : ℤ) = 8 * n ^ 2 - x ^ 2 - y ^ 2 := by linarith
  have he := aux_F2_perm_spread P σ
  rw [ha', hb', hc] at he
  unfold typeI
  exact_mod_cast he

theorem distinct_full_chords {n s u : ℤ} {P : Fin 3 → Piece}
    (h : Admissible n P) (hf : FullChords n P s u) : s ≠ u := by
  obtain ⟨_, _, _, _, σ, hs, hu⟩ := hf
  intro he
  subst u
  exact (h.2 (σ.injective.ne (by decide : (0 : Fin 3) ≠ 1))) (same_offset_congruent hs hu)

end HexD3
