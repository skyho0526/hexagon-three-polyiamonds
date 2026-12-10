module

public import HexD3Lib.Defs
public import HexD3Lib.N_G2

@[expose] public section

namespace HexD3

lemma aux_T1_combine {a b u v x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hu : u ≤ x) (hv : v ≤ y) :
    a * u + b * v ≤ a * x + b * y :=
  add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)

lemma aux_T1_convex (B : GridBounds) : Convex ℝ B.toRegion := by
  intro p hp q hq a b ha hb hab
  simp only [GridBounds.toRegion, Set.mem_setOf_eq] at hp hq ⊢
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rcases hp with ⟨h1,h2,h3,h4,h5,h6⟩
  rcases hq with ⟨k1,k2,k3,k4,k5,k6⟩
  have f1 := aux_T1_combine ha hb hab h1 k1
  have f2 := aux_T1_combine ha hb hab h2 k2
  have f3 := aux_T1_combine ha hb hab h3 k3
  have f4 := aux_T1_combine ha hb hab h4 k4
  have f5 := aux_T1_combine ha hb hab h5 k5
  have f6 := aux_T1_combine ha hb hab h6 k6
  have e (z : ℝ) : a * z + b * z = z := by rw [← add_mul, hab, one_mul]
  rw [e] at f1 f2 f3 f4 f5 f6
  exact ⟨f1, f2, f3, f4, by nlinarith only [f5], by nlinarith only [f6]⟩

lemma aux_T1_poly (B : GridBounds) (h : (interior B.toRegion).Nonempty) :
    IsPolyiamond (cellsInBounds B) := by
  have he := cellsInBounds_region h
  constructor
  · obtain ⟨p, hp⟩ := h
    have hp' : p ∈ region (cellsInBounds B) := by rw [he]; exact interior_subset hp
    simp only [region, Set.mem_iUnion] at hp'
    obtain ⟨c, hc, _⟩ := hp'
    exact ⟨c, hc⟩
  · rw [he]
    exact aux_T1_convex B

lemma aux_T1_interior {n s t : ℤ} (hs : 0 < s) (hsn : s < n)
    (ht : -n < t) (hts : s + t < n) (i : Fin 3) :
    (interior (tBounds n s t i).toRegion).Nonempty := by
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs
  have hsnr : (s : ℝ) < n := by exact_mod_cast hsn
  have htr : -(n : ℝ) < t := by exact_mod_cast ht
  have htsr : (s : ℝ) + t < n := by exact_mod_cast hts
  fin_cases i
  · rw [gridBounds_interior]
    refine ⟨(((s : ℝ) + n) / 2, -(s : ℝ) / 2), ?_⟩
    norm_num [tBounds, capBounds, hexBounds]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rw [gridBounds_interior]
    refine ⟨((s : ℝ) / 2, ((t : ℝ) - n) / 2), ?_⟩
    norm_num [tBounds, capBounds, hexBounds]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rw [gridBounds_interior]
    refine ⟨((s : ℝ) / 2, ((t : ℝ) + n) / 2), ?_⟩
    norm_num [tBounds, capBounds, hexBounds]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem t_partition {n x t : ℤ} (hx : n < x) (hxn : x < 2 * n)
    (ht : -n < t) (htx : t < x - n) :
    IsPartition n (boundsPartition (tBounds n (2 * n - x) t)) ∧
      TForm n (boundsPartition (tBounds n (2 * n - x) t)) (2 * n - x) t := by
  have hs : 0 < 2 * n - x := by omega
  have hsn : 2 * n - x < n := by omega
  have hts : 2 * n - x + t < n := by omega
  have hr (i : Fin 3) : region (boundsPartition (tBounds n (2 * n - x) t) i) =
      (tBounds n (2 * n - x) t i).toRegion :=
    cellsInBounds_region (aux_T1_interior hs hsn ht hts i)
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · intro i
      exact aux_T1_poly _ (aux_T1_interior hs hsn ht hts i)
    · ext p
      simp only [Set.mem_iUnion, hr, hex, Set.mem_setOf_eq, abs_le]
      simp only [tBounds, capBounds, hexBounds, GridBounds.toRegion, Int.cast_neg,
        Int.cast_sub, Int.cast_mul, Int.cast_ofNat] at *
      constructor
      · have hsr : (0 : ℝ) < (2 * n - x : ℤ) := by exact_mod_cast hs
        have hsnr : ((2 * n - x : ℤ) : ℝ) < n := by exact_mod_cast hsn
        have htr : -(n : ℝ) < t := by exact_mod_cast ht
        have htsr : ((2 * n - x + t : ℤ) : ℝ) < n := by exact_mod_cast hts
        push_cast at hsr hsnr htsr
        rintro ⟨i, hi⟩
        fin_cases i <;> norm_num [] at hi <;> rcases hi with ⟨a,b,c,d,e,f⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · intro hp
        by_cases h : (2 * (n : ℝ) - x) ≤ p.1
        · refine ⟨0, ?_⟩
          norm_num []
          exact ⟨by linarith, hp.1.2, hp.2.1.1, hp.2.1.2, hp.2.2.1, hp.2.2.2⟩
        · by_cases h' : p.2 ≤ (t : ℝ)
          · refine ⟨1, ?_⟩
            norm_num []
            exact ⟨hp.1.1, le_of_not_ge h, hp.2.1.1, h', hp.2.2.1, hp.2.2.2⟩
          · refine ⟨2, ?_⟩
            norm_num []
            exact ⟨hp.1.1, le_of_not_ge h, le_of_not_ge h', hp.2.1.2, hp.2.2.1, hp.2.2.2⟩
    · intro i j hij
      rw [hr i, hr j, gridBounds_interior, gridBounds_interior]
      rw [Set.disjoint_left]
      intro p hp hq
      fin_cases i <;> fin_cases j <;>
        simp_all [tBounds, capBounds, hexBounds] <;> linarith
  · refine ⟨?_, ?_, ?_, ⟨0, false⟩, Equiv.refl _, ?_⟩
    · rw [abs_lt]; omega
    · rw [abs_lt]; omega
    · rw [abs_lt]; omega
    · intro i
      have hf : frame (0, false) = id := by funext p; rfl
      rw [hf]
      simpa only [id_eq, Set.image_id', Equiv.refl_apply] using hr i

end HexD3
