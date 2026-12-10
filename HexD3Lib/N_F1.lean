module

public import HexD3Lib.Defs
public import HexD3Lib.N_G2
public import HexD3Lib.N_S2

@[expose] public section

namespace HexD3

lemma aux_F1_convex (B : GridBounds) : Convex ℝ B.toRegion := by
  intro p hp q hq a b ha hb hab
  simp only [GridBounds.toRegion, Set.mem_setOf_eq] at hp hq ⊢
  change _ ≤ a * p.1 + b * q.1 ∧ a * p.1 + b * q.1 ≤ _ ∧ _ ≤ a * p.2 + b * q.2 ∧ a * p.2 + b * q.2 ≤ _ ∧ _ ≤ (a * p.1 + b * q.1) + (a * p.2 + b * q.2) ∧ (a * p.1 + b * q.1) + (a * p.2 + b * q.2) ≤ _
  rcases hp with ⟨h1,h2,h3,h4,h5,h6⟩
  rcases hq with ⟨k1,k2,k3,k4,k5,k6⟩
  have := mul_nonneg ha (sub_nonneg.mpr h1)
  have := mul_nonneg hb (sub_nonneg.mpr k1)
  have := mul_nonneg ha (sub_nonneg.mpr h2)
  have := mul_nonneg hb (sub_nonneg.mpr k2)
  have := mul_nonneg ha (sub_nonneg.mpr h3)
  have := mul_nonneg hb (sub_nonneg.mpr k3)
  have := mul_nonneg ha (sub_nonneg.mpr h4)
  have := mul_nonneg hb (sub_nonneg.mpr k4)
  have := mul_nonneg ha (sub_nonneg.mpr h5)
  have := mul_nonneg hb (sub_nonneg.mpr k5)
  have := mul_nonneg ha (sub_nonneg.mpr h6)
  have := mul_nonneg hb (sub_nonneg.mpr k6)
  have := congrArg (fun z : ℝ => z * (B.aLo : ℝ)) hab
  have := congrArg (fun z : ℝ => z * (B.aHi : ℝ)) hab
  have := congrArg (fun z : ℝ => z * (B.bLo : ℝ)) hab
  have := congrArg (fun z : ℝ => z * (B.bHi : ℝ)) hab
  have := congrArg (fun z : ℝ => z * (B.sumLo : ℝ)) hab
  have := congrArg (fun z : ℝ => z * (B.sumHi : ℝ)) hab
  repeat' apply And.intro
  all_goals nlinarith

lemma aux_F1_nonempty {B : GridBounds} (h : (interior B.toRegion).Nonempty) :
    (cellsInBounds B).Nonempty := by
  have hr := cellsInBounds_region h
  obtain ⟨p, hp⟩ := h
  have hp' : p ∈ region (cellsInBounds B) := hr ▸ interior_subset hp
  simp only [region, Set.mem_iUnion] at hp'
  obtain ⟨c, hc, _⟩ := hp'
  exact ⟨c, hc⟩

lemma aux_F1_interior {n s u : ℤ} (hs : 0 < s) (hsn : s < n)
    (hu : 0 < u) (hun : u < n) :
    ∀ i : Fin 3, (interior (parallelBounds n s u i).toRegion).Nonempty := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (lt_trans hs hsn)
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hsn' : (s : ℝ) < n := by exact_mod_cast hsn
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hun' : (u : ℝ) < n := by exact_mod_cast hun
  intro i
  fin_cases i
  · rw [gridBounds_interior]
    refine ⟨(((s : ℝ) + n) / 2, 0), ?_⟩
    norm_num [parallelBounds, capBounds, hexBounds] 
    repeat' apply And.intro
    all_goals first | assumption | linarith
  · rw [gridBounds_interior]
    refine ⟨(-((u : ℝ) + n) / 2, 0), ?_⟩
    norm_num [parallelBounds, capBounds, hexBounds] 
    repeat' apply And.intro
    all_goals first | assumption | linarith
  · rw [gridBounds_interior]
    refine ⟨((0 : ℝ), 0), ?_⟩
    norm_num [parallelBounds, capBounds, hexBounds] 
    repeat' apply And.intro
    all_goals first | assumption | linarith

-- F1
theorem parallel_partition {n x y : ℤ} (hx : n < x) (hxn : x < 2 * n)
    (hy : n < y) (hyn : y < 2 * n) :
    IsPartition n (boundsPartition (parallelBounds n (2 * n - x) (2 * n - y))) ∧
      FullChords n (boundsPartition (parallelBounds n (2 * n - x) (2 * n - y)))
        (2 * n - x) (2 * n - y) := by
  have hs : 0 < 2 * n - x := by omega
  have hsn : 2 * n - x < n := by omega
  have hu : 0 < 2 * n - y := by omega
  have hun : 2 * n - y < n := by omega
  have hi := aux_F1_interior hs hsn hu hun
  have hr : ∀ i, region (boundsPartition (parallelBounds n (2*n-x) (2*n-y)) i) =
      (parallelBounds n (2*n-x) (2*n-y) i).toRegion := by
    intro i
    exact cellsInBounds_region (hi i)
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · intro i
      exact ⟨aux_F1_nonempty (hi i), (hr i).symm ▸ aux_F1_convex _⟩
    · ext p
      simp only [Set.mem_iUnion, hr]
      simp [Fin.exists_fin_succ, parallelBounds, capBounds, hexBounds, GridBounds.toRegion, hex,
        abs_le, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      have hsR : (0 : ℝ) < (2*n-x : ℤ) := by exact_mod_cast hs
      have hsnR : ((2*n-x : ℤ) : ℝ) < n := by exact_mod_cast hsn
      have huR : (0 : ℝ) < (2*n-y : ℤ) := by exact_mod_cast hu
      have hunR : ((2*n-y : ℤ) : ℝ) < n := by exact_mod_cast hun
      push_cast at hsR hsnR huR hunR
      constructor
      · rintro (⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ | ⟨_, _, _, _, _, _⟩)
        all_goals repeat' apply And.intro
        all_goals linarith
      · intro hp
        rcases hp with ⟨⟨h1,h2⟩,⟨h3,h4⟩,⟨h5,h6⟩⟩
        have hs' : (0 : ℝ) < (2*n-x : ℤ) := by exact_mod_cast hs
        have hu' : (0 : ℝ) < (2*n-y : ℤ) := by exact_mod_cast hu
        by_cases h : (2*n-x : ℝ) ≤ p.1
        · exact Or.inl ⟨by linarith,h2,h3,h4,h5,h6⟩
        · by_cases h' : p.1 ≤ -(2*n-y : ℝ)
          · exact Or.inr (Or.inl ⟨h1,by linarith,h3,h4,h5,h6⟩)
          · exact Or.inr (Or.inr ⟨by linarith, by linarith,h3,h4,h5,h6⟩)
    · intro i j hij
      rw [Set.disjoint_left]
      intro p hpi hpj
      rw [hr i, gridBounds_interior] at hpi
      rw [hr j, gridBounds_interior] at hpj
      have hsR : (0 : ℝ) < (2*n-x : ℤ) := by exact_mod_cast hs
      have huR : (0 : ℝ) < (2*n-y : ℤ) := by exact_mod_cast hu
      push_cast at hsR huR
      simp only [Set.mem_setOf_eq] at hpi hpj
      fin_cases i <;> fin_cases j <;> try contradiction <;>
        dsimp [parallelBounds, capBounds, hexBounds] at hpi hpj
      all_goals norm_num at hpi hpj
      all_goals rcases hpi with ⟨hpi1,hpi2,_,_,_,_⟩
      all_goals rcases hpj with ⟨hpj1,hpj2,_,_,_,_⟩
      all_goals norm_num [parallelBounds, capBounds, hexBounds] at hpi1 hpi2 hpj1 hpj2
      all_goals linarith
  · refine ⟨by omega, by omega, by omega, by omega, Equiv.refl _, ?_, ?_⟩
    · refine ⟨⟨0, false⟩, ?_⟩
      have hf : frame (0, false) = id := by funext p; rfl
      rw [hf, Set.image_id]
      exact hr 0
    · refine ⟨⟨3, false⟩, ?_⟩
      change region (boundsPartition (parallelBounds n (2*n-x) (2*n-y)) 1) = _
      rw [hr 1]
      ext p
      simp [parallelBounds, capBounds, hexBounds, GridBounds.toRegion, frame, rotate60,
        Function.iterate_succ_apply, Set.mem_image, Prod.ext_iff]
      constructor
      · rintro ⟨a,b,c,d,e,f⟩
        refine ⟨-p.1, -p.2, ?_, by simp, by simp⟩
        repeat' apply And.intro
        all_goals linarith
      · rintro ⟨a,b,⟨h1,h2,h3,h4,h5,h6⟩,ha,hb⟩
        rw [← ha, ← hb]
        repeat' apply And.intro
        all_goals linarith

end HexD3
