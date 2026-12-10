module

public import HexD3Lib.Defs
public import HexD3Lib.N_G2
public import HexD3Lib.N_G3
public import HexD3Lib.N_G6
public import HexD3Lib.N_G7
public import HexD3Lib.N_S3

@[expose] public section

namespace HexD3

lemma aux_G8_first_chord {n : ℤ} {P : Fin 3 → Piece} (h : IsPartition n P)
    (hno : ∀ p, ¬ JunctionAt n P p) :
    ∃ (i j : Fin 3) (d : Fin 3) (k : ℤ), i ≠ j ∧
      (interior (hex n) ∩ interface P i j).Nonempty ∧
      interface P i j = hex n ∩ gridLine d k := by
  obtain ⟨p, i, j, hij, hp, hpij⟩ := interior_interface_exists h
  have hn : ∀ p ∈ interface P i j, ¬ JunctionAt n P p := by
    intro p _
    exact hno p
  have hi : (interior (hex n) ∩ interface P i j).Nonempty := ⟨p, hp, hpij⟩
  obtain ⟨d, k, hk⟩ := interface_full_no_junction h hij hi hn
  exact ⟨i, j, d, k, hij, hi, hk⟩

lemma aux_G8_chord_bounds {n k : ℤ} {d : Fin 3}
    (h : (interior (hex n) ∩ gridLine d k).Nonempty) : -n < k ∧ k < n := by
  obtain ⟨p, hp, hk⟩ := h
  have heq : hex n = (hexBounds n).toRegion := by
    ext q
    simp only [hex, hexBounds, GridBounds.toRegion, Set.mem_ofPred_eq, abs_le, Int.cast_neg]
    tauto
  rw [heq, gridBounds_interior] at hp
  simp only [Set.mem_ofPred_eq, hexBounds, Int.cast_neg] at hp
  have hc : axisCoord d p = (k : ℝ) := hk
  have hr : -(n : ℝ) < (k : ℝ) ∧ (k : ℝ) < n := by
    fin_cases d <;> simp [axisCoord] at hc <;> rcases hp with ⟨h1, h2, h3, h4, h5, h6⟩ <;> constructor <;> linarith
  constructor
  · exact_mod_cast hr.1
  · exact_mod_cast hr.2

lemma aux_G8_cap_of_cut {n k : ℤ} {S : Piece} (d : Fin 3) (up : Bool)
    (h : region S = hex n ∩ cutSide d k up) (hlo : -n < k) (hhi : k < n) :
    CapAt n S (if up then k else -k) := by
  obtain ⟨g, hg⟩ := normalize_chord_side n k d up hlo hhi
  exact ⟨g, h.trans hg⟩

lemma aux_G8_region_subset {n : ℤ} {P : Fin 3 → Piece} (h : IsPartition n P)
    (i : Fin 3) : region (P i) ⊆ hex n := by
  intro p hp
  rw [← h.2.1]
  exact Set.mem_iUnion.mpr ⟨i, hp⟩

lemma aux_G8_no_third_on_chord {n : ℤ} {P : Fin 3 → Piece}
    (hno : ∀ p, ¬ JunctionAt n P p) {i j l : Fin 3}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    {p : Point} (hp : p ∈ interior (hex n)) (hpi : p ∈ region (P i))
    (hpj : p ∈ region (P j)) : p ∉ region (P l) := by
  intro hpl
  apply hno p
  refine ⟨hp, ?_⟩
  intro m
  have hm : m = i ∨ m = j ∨ m = l := by
    fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases m <;>
      simp_all
  rcases hm with rfl | rfl | rfl
  · exact hpi
  · exact hpj
  · exact hpl

lemma aux_G8_interfaces_disjoint_inside {n : ℤ} {P : Fin 3 → Piece}
    (hno : ∀ p, ¬ JunctionAt n P p) {i j l : Fin 3}
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    Disjoint (interior (hex n) ∩ interface P i j) (interface P i l) := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  exact aux_G8_no_third_on_chord hno hij hil hjl hp.1 hp.2.1 hp.2.2 hq.2

lemma aux_G8_interior_disjoint_region {n : ℤ} {P : Fin 3 → Piece}
    (h : IsPartition n P) {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (interior (region (P i))) (region (P j)) := by
  have hd := h.2.2 hij
  have hc : region (P j) = closure (interior (region (P j))) :=
    (polyiamond_closed_solid (h.1 j)).2.2.symm
  rw [hc]
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  have hs : interior (region (P j)) ⊆ (interior (region (P i)))ᶜ := by
    intro y hy hiy
    exact Set.disjoint_left.mp hd hiy hy
  have hclosure := closure_minimal hs isOpen_interior.isClosed_compl
  exact hclosure hxj hxi

lemma aux_G8_interface_avoids_interiors {n : ℤ} {P : Fin 3 → Piece}
    (h : IsPartition n P) {i j : Fin 3} (hij : i ≠ j) (m : Fin 3) :
    Disjoint (interior (region (P m))) (interface P i j) := by
  apply Set.disjoint_left.mpr
  intro p hp hpij
  by_cases hmi : m = i
  · subst m
    exact Set.disjoint_left.mp (aux_G8_interior_disjoint_region h hij) hp hpij.2
  · exact Set.disjoint_left.mp (aux_G8_interior_disjoint_region h hmi) hp hpij.1

lemma aux_G8_piece_on_one_side {n k : ℤ} {P : Fin 3 → Piece}
    (h : IsPartition n P) {i j : Fin 3} (hij : i ≠ j) {d : Fin 3}
    (heq : interface P i j = hex n ∩ gridLine d k) (m : Fin 3) :
    (∀ p ∈ interior (region (P m)), (k : ℝ) < axisCoord d p) ∨
    (∀ p ∈ interior (region (P m)), axisCoord d p < (k : ℝ)) := by
  have hc : Continuous (axisCoord d) := by
    fin_cases d
    · exact continuous_fst
    · exact continuous_snd
    · exact continuous_fst.add continuous_snd
  have hn : ∀ p ∈ interior (region (P m)), axisCoord d p ≠ (k : ℝ) := by
    intro p hp he
    have hphex : p ∈ hex n := aux_G8_region_subset h m (interior_subset hp)
    have hpij : p ∈ interface P i j := by
      rw [heq]
      exact ⟨hphex, he⟩
    exact Set.disjoint_left.mp (aux_G8_interface_avoids_interiors h hij m) hp hpij
  have hp := ((h.1 m).2.interior.isPreconnected).mapsTo_Ioi_or_Iio hc.continuousOn hn
  exact hp

private lemma exists_third_piece (i j : Fin 3) (hij : i ≠ j) :
    ∃ k : Fin 3, k ≠ i ∧ k ≠ j ∧ ∀ m : Fin 3, m = i ∨ m = j ∨ m = k := by
  fin_cases i <;> fin_cases j <;> simp_all <;> first
    | exact ⟨2, by decide, by decide, by intro m; fin_cases m <;> simp⟩
    | exact ⟨1, by decide, by decide, by intro m; fin_cases m <;> simp⟩
    | exact ⟨0, by decide, by decide, by intro m; fin_cases m <;> simp⟩

private lemma isolate_full_chord {n : ℤ} {P : Fin 3 → Piece} (h : IsPartition n P)
    {i j : Fin 3} (hij : i ≠ j) {d : Fin 3} {k : ℤ}
    (hline : interface P i j = hex n ∩ gridLine d k)
    (hint : (interior (hex n) ∩ gridLine d k).Nonempty) :
    ∃ a : Fin 3, (a = i ∨ a = j) ∧ ∃ up : Bool, region (P a) = hex n ∩ cutSide d k up := by
  obtain ⟨p,hp,hpl⟩ := hint
  have hpij : p ∈ interface P i j := hline.symm ▸ ⟨interior_subset hp, hpl⟩
  let v : Point := ![(0,1),(1,0),(1,-1)] d
  obtain ⟨t,ht,htint⟩ := open_pos_smul isOpen_interior hp v
  let q := p + t • v
  have hqL : q ∈ gridLine d k := by
    fin_cases d <;> simp [q,v,gridLine,axisCoord] at hpl ⊢ <;> linarith
  have hpq : p ≠ q := by
    intro he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    fin_cases d <;> simp [q,v] at h1 h2 <;> linarith
  have hqij : q ∈ interface P i j := hline.symm ▸ ⟨interior_subset htint,hqL⟩
  obtain ⟨f,c,hf,hi,hj⟩ := interface_separation h hij
  have he (x : Point) (hx : x ∈ interface P i j) : f x = c :=
    le_antisymm (hi x hx.1) (hj x hx.2)
  have hf' : f.toLinearMap ≠ 0 := fun ez => hf (ContinuousLinearMap.ext fun x =>
    congrFun (congrArg DFunLike.coe ez) x)
  obtain ⟨r,hr,hrf⟩ := linear_eq_axis_of_two_points f.toLinearMap hf' hpl hqL hpq
    ((he p hpij).trans (he q hqij).symm)
  have hfc (x : Point) : f x = r * axisCoord d x := hrf x
  have hc : c = r * (k : ℝ) := by rw [← he p hpij, hfc, show axisCoord d p = (k : ℝ) from hpl]
  have hsplit (m : Fin 3) :
      ∃ b : Bool, ∀ x ∈ interior (region (P m)),
        if b then (k : ℝ) < axisCoord d x else axisCoord d x < (k : ℝ) := by
    rcases aux_G8_piece_on_one_side h hij hline m with hm | hm
    · exact ⟨true, fun x hx => hm x hx⟩
    · exact ⟨false, fun x hx => hm x hx⟩
  choose side hs using hsplit
  have hweak (m : Fin 3) : region (P m) ⊆ cutSide d k (side m) := by
    rw [← (polyiamond_closed_solid (h.1 m)).2.2]
    have hs' := hs m
    cases hb : side m
    · simp only [cutSide,hb,Bool.false_eq_true,if_false,if_true] at hs' ⊢
      exact closure_minimal (fun x hx => (hs' x hx).le)
        (isClosed_le (axisCoord_continuous d) continuous_const)
    · simp only [cutSide,hb,Bool.false_eq_true,if_false,if_true] at hs' ⊢
      exact closure_minimal (fun x hx => (hs' x hx).le)
        (isClosed_le continuous_const (axisCoord_continuous d))
  have hop : side i ≠ side j := by
    obtain ⟨x,hx⟩ := (polyiamond_closed_solid (h.1 i)).2.1
    obtain ⟨y,hy⟩ := (polyiamond_closed_solid (h.1 j)).2.1
    have hix := hi x (interior_subset hx)
    have hjy := hj y (interior_subset hy)
    rw [hfc,hc] at hix hjy
    intro hh
    have hsx := hs i x hx
    have hsy := hs j y hy
    rw [hh] at hsx
    rcases lt_or_gt_of_ne hr with hn | hn
    · rw [mul_le_mul_left_of_neg hn] at hix hjy
      cases hb : side j <;> simp [hb] at hsx hsy <;> linarith
    · rw [mul_le_mul_iff_of_pos_left hn] at hix hjy
      cases hb : side j <;> simp [hb] at hsx hsy <;> linarith
  have hisolate (a : Fin 3) (hone : ∀ m, side m = side a → m = a) :
      region (P a) = hex n ∩ cutSide d k (side a) := by
    apply Set.Subset.antisymm
    · intro x hx
      exact ⟨aux_G8_region_subset h a hx, hweak a hx⟩
    obtain ⟨y,hy⟩ := (polyiamond_closed_solid (h.1 a)).2.1
    have hys := hs a y hy
    have hyhex := aux_G8_region_subset h a (interior_subset hy)
    intro x hx
    have hclosed := (polyiamond_closed_solid (h.1 a)).1
    have hseg : openSegment ℝ y x ⊆ region (P a) := by
      intro z hz
      have hzhex := (aux_G5_hex_convex n).openSegment_subset hyhex hx.1 hz
      rw [← h.2.1] at hzhex
      obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hzhex
      suffices heq : side m = side a by rwa [hone m heq] at hm
      have hmw := hweak m hm
      obtain ⟨α,β,hα,hβ,hab,rfl⟩ := hz
      have hzcoord : axisCoord d (α • y + β • x) =
          α * axisCoord d y + β * axisCoord d x := by
        simp [← axisLinear_apply, smul_eq_mul]
      have hxs := hx.2
      cases ha : side a <;> cases hm : side m <;>
        simp [ha, hm, cutSide, hzcoord] at hys hxs hmw ⊢
      all_goals nlinarith [mul_pos hα (sub_pos.mpr hys),
        mul_nonneg hβ.le (sub_nonneg.mpr hxs), congrArg (fun t : ℝ => t * (k : ℝ)) hab]
    apply closure_minimal hseg hclosed
    rw [closure_openSegment]
    exact right_mem_segment ℝ y x
  obtain ⟨l,hli,hlj,hall⟩ := exists_third_piece i j hij
  by_cases hl : side l = side i
  · refine ⟨j,Or.inr rfl,side j,hisolate j ?_⟩
    intro m hm
    rcases hall m with rfl | rfl | rfl
    · exact (hop hm).elim
    · rfl
    · exact (hop (hl.symm.trans hm)).elim
  · refine ⟨i,Or.inl rfl,side i,hisolate i ?_⟩
    intro m hm
    rcases hall m with rfl | rfl | rfl
    · rfl
    · exact (hop hm.symm).elim
    · exact (hl hm).elim

private lemma second_interface {n : ℤ} {P : Fin 3 → Piece} (h : IsPartition n P)
    {a i j : Fin 3} (hai : a ≠ i) (haj : a ≠ j) (hij : i ≠ j)
    (hall : ∀ m : Fin 3, m = i ∨ m = j ∨ m = a)
    {d : Fin 3} {k : ℤ} {up : Bool} (ha : region (P a) = hex n ∩ cutSide d k up) :
    (interior (hex n) ∩ interface P i j).Nonempty := by
  let D := interior (hex n) ∩ (cutSide d k up)ᶜ
  have hD : Convex ℝ D := by
    apply (aux_G5_hex_convex n).interior.inter
    cases up
    · change Convex ℝ {x | ¬ axisCoord d x ≤ (k : ℝ)}
      convert (convex_Ioi (k : ℝ)).linear_preimage (axisLinear d) using 1
      ext x
      simp [axisLinear_apply]
    · change Convex ℝ {x | ¬ (k : ℝ) ≤ axisCoord d x}
      convert (convex_Iio (k : ℝ)).linear_preimage (axisLinear d) using 1
      ext x
      simp [axisLinear_apply]
  have hsub (m : Fin 3) (hm : m ≠ a) : interior (region (P m)) ⊆ D := by
    intro x hx
    refine ⟨interior_mono (aux_G8_region_subset h m) hx,?_⟩
    intro hxc
    apply Set.disjoint_left.mp (aux_G8_interior_disjoint_region h hm) hx
    rw [ha]
    exact ⟨aux_G8_region_subset h m (interior_subset hx),hxc⟩
  have hcover : D ⊆ region (P i) ∪ region (P j) := by
    intro x hx
    have hhex := interior_subset hx.1
    rw [← h.2.1] at hhex
    obtain ⟨m,hm⟩ := Set.mem_iUnion.mp hhex
    rcases hall m with rfl | rfl | rfl
    · exact Or.inl hm
    · exact Or.inr hm
    · rw [ha] at hm
      exact (hx.2 hm.2).elim
  have hn : (D ∩ interface P i j).Nonempty := by
    by_contra hn
    have he := Set.not_nonempty_iff_eq_empty.mp hn
    have hclosed (m : Fin 3) := (polyiamond_closed_solid (h.1 m)).1
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hD.isPreconnected
      (region (P i)) (region (P j)) (hclosed i) (hclosed j) hcover he with hc | hc
    · obtain ⟨x,hx⟩ := (polyiamond_closed_solid (h.1 j)).2.1
      exact Set.disjoint_left.mp (aux_G8_interior_disjoint_region h hij.symm) hx
        (hc (hsub j haj.symm hx))
    · obtain ⟨x,hx⟩ := (polyiamond_closed_solid (h.1 i)).2.1
      exact Set.disjoint_left.mp (aux_G8_interior_disjoint_region h hij) hx
        (hc (hsub i hai.symm hx))
  obtain ⟨x,hx,hxij⟩ := hn
  exact ⟨x,hx.1,hxij⟩

theorem full_chords_no_junction {n : ℤ} {P : Fin 3 → Piece} (h : IsPartition n P)
    (hno : ∀ p, ¬ JunctionAt n P p) : ∃ s u, FullChords n P s u := by
  obtain ⟨i,j,d,k,hij,hi,heq⟩ := aux_G8_first_chord h hno
  have hint : (interior (hex n) ∩ gridLine d k).Nonempty := by
    obtain ⟨x,hx,hxij⟩ := hi
    rw [heq] at hxij
    exact ⟨x,hx,hxij.2⟩
  obtain ⟨a,_,up,ha⟩ := isolate_full_chord h hij heq hint
  obtain ⟨b,c,hab,hac,hbc,hall⟩ :
      ∃ b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ m : Fin 3, m = b ∨ m = c ∨ m = a := by
    fin_cases a <;> first
      | exact ⟨1,2,by decide,by decide,by decide,by intro m; fin_cases m <;> simp⟩
      | exact ⟨0,2,by decide,by decide,by decide,by intro m; fin_cases m <;> simp⟩
      | exact ⟨0,1,by decide,by decide,by decide,by intro m; fin_cases m <;> simp⟩
  have hsec := second_interface h hab hac hbc hall ha
  obtain ⟨e,l,heq'⟩ := interface_full_no_junction h hbc hsec (fun x _ => hno x)
  have hint' : (interior (hex n) ∩ gridLine e l).Nonempty := by
    obtain ⟨x,hx,hxij⟩ := hsec
    rw [heq'] at hxij
    exact ⟨x,hx,hxij.2⟩
  obtain ⟨a',haa',up',ha'⟩ := isolate_full_chord h hbc heq' hint'
  have hne : a ≠ a' := by rcases haa' with rfl | rfl <;> assumption
  obtain ⟨m,hma,hma',_⟩ := exists_third_piece a a' hne
  let f : Fin 3 → Fin 3 := ![a,a',m]
  have hf : Function.Injective f := by
    intro x y he
    fin_cases x <;> fin_cases y <;> simp_all [f, eq_comm]
  let σ := Equiv.ofBijective f ⟨hf,Finite.injective_iff_surjective.mp hf⟩
  obtain ⟨hk,hk'⟩ := aux_G8_chord_bounds hint
  obtain ⟨hl,hl'⟩ := aux_G8_chord_bounds hint'
  refine ⟨if up then k else -k, if up' then l else -l, ?_, ?_, ?_, ?_, σ, ?_, ?_⟩
  · cases up <;> simp <;> omega
  · cases up <;> simp <;> omega
  · cases up' <;> simp <;> omega
  · cases up' <;> simp <;> omega
  · exact aux_G8_cap_of_cut d up ha hk hk'
  · exact aux_G8_cap_of_cut e up' ha' hl hl'

end HexD3
