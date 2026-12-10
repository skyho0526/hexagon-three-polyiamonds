module

public import HexD3Lib.N_G7
public import HexD3Lib.GridRays
public import HexD3Lib.N_G4
public import HexD3Lib.N_G5
public import HexD3Lib.N_G6

@[expose] public section

namespace HexD3

/-- Three nonadjacent lattice directions must alternate. -/
theorem aux_G9_nonadjacent_directions :
    ∀ a b c : Fin 6,
      a ≠ b → b ≠ c → c ≠ a →
      a + 1 ≠ b → b + 1 ≠ a →
      b + 1 ≠ c → c + 1 ≠ b →
      c + 1 ≠ a → a + 1 ≠ c →
      (b = a + 2 ∧ c = a + 4) ∨ (b = a + 4 ∧ c = a + 2) := by
  decide

theorem aux_G9_junction_in_interface {n : ℤ} {P : Fin 3 → Piece}
    {v : ℤ × ℤ} (hv : JunctionAt n P (latticePoint v)) (i j : Fin 3) :
    latticePoint v ∈ interface P i j := by
  exact ⟨hv.2 i, hv.2 j⟩

theorem aux_G9_nonadjacent_range (a b c : Fin 6)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (hab1 : a + 1 ≠ b) (hba1 : b + 1 ≠ a)
    (hbc1 : b + 1 ≠ c) (hcb1 : c + 1 ≠ b)
    (hca1 : c + 1 ≠ a) (hac1 : a + 1 ≠ c) :
    ({a, b, c} : Set (Fin 6)) = {a, a + 2, a + 4} := by
  rcases aux_G9_nonadjacent_directions a b c hab hbc hca hab1 hba1 hbc1 hcb1 hca1 hac1 with h | h
  · rcases h with ⟨rfl, rfl⟩
    rfl
  · rcases h with ⟨rfl, rfl⟩
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto

/-- Each pairwise intersection at the junction is a lattice segment. -/
theorem aux_G9_interface_segment {n : ℤ} {P : Fin 3 → Piece}
    (h : IsPartition n P) {v : ℤ × ℤ}
    (hv : JunctionAt n P (latticePoint v)) {i j : Fin 3} (hij : i ≠ j) :
    ∃ u w : ℤ × ℤ, interface P i j = segment ℝ (latticePoint u) (latticePoint w) ∧
      (u = w ∨ ∃ (d : Fin 3) (k : ℤ), interface P i j ⊆ gridLine d k) := by
  rcases interface_segment h hij with hempty | hsegment
  · have hp := aux_G9_junction_in_interface hv i j
    rw [hempty] at hp
    exact False.elim hp
  · exact hsegment

/-- Every piece at an interior junction owns at least one incident cell. -/
theorem aux_G9_incident_owned {n : ℤ} {P : Fin 3 → Piece}
    (h : IsPartition n P) {v : ℤ × ℤ}
    (hv : JunctionAt n P (latticePoint v)) (i : Fin 3) :
    ∃ d : Fin 6, incidentCell v d ∈ P i := by
  obtain ⟨start, width, hw, _, _, hs⟩ := (interior_vertex_labels h hv.1).2 i (hv.2 i)
  refine ⟨start, (hs start).2 ?_⟩
  refine ⟨0, hw, ?_⟩
  simp [Nat.mod_eq_of_lt start.isLt]

/-- No piece can occupy all six sectors at a three-piece junction. -/
theorem aux_G9_sector_width {n : ℤ} {P : Fin 3 → Piece}
    (h : IsPartition n P) {v : ℤ × ℤ}
    (hv : JunctionAt n P (latticePoint v)) (i : Fin 3) :
    ∃ (start : Fin 6) (width : ℕ), 1 ≤ width ∧ width ≤ 3 ∧
      Sector (P i) v start width := by
  obtain ⟨start, width, hw, hw6, hw3, hs⟩ :=
    (interior_vertex_labels h hv.1).2 i (hv.2 i)
  refine ⟨start, width, hw, ?_, hs⟩
  rcases hw3 with hw3 | hw6eq
  · exact hw3
  · have hne : i + 1 ≠ i := by
      fin_cases i <;> decide
    obtain ⟨d, hd⟩ := aux_G9_incident_owned h hv (i + 1)
    have hall : incidentCell v d ∈ P i := by
      apply (hs d).2
      refine ⟨(d.val + 6 - start.val) % 6, ?_, ?_⟩
      · rw [hw6eq]
        exact Nat.mod_lt _ (by decide)
      · have hdlt := d.isLt
        have hslt := start.isLt
        omega
    obtain ⟨j, hj, hjuniq⟩ := (interior_vertex_labels h hv.1).1 d
    exact False.elim (hne ((hjuniq (i + 1) hd).trans (hjuniq i hall).symm))

/-- Any shared boundary point lies in the ambient hexagon. -/
theorem aux_G9_interface_subset_hex {n : ℤ} {P : Fin 3 → Piece}
    (h : IsPartition n P) (i j : Fin 3) : interface P i j ⊆ hex n := by
  intro p hp
  rw [← h.2.1]
  exact Set.mem_iUnion.mpr ⟨i, hp.1⟩

/-- Three positive sector widths at most three, totaling six, are 1/2/3 or 2/2/2. -/
theorem aux_G9_width_patterns (a b c : ℕ)
    (ha : 1 ≤ a ∧ a ≤ 3) (hb : 1 ≤ b ∧ b ≤ 3)
    (hc : 1 ≤ c ∧ c ≤ 3) (hs : a + b + c = 6) :
    (a = 2 ∧ b = 2 ∧ c = 2) ∨ a = 3 ∨ b = 3 ∨ c = 3 := by
  omega

lemma cell_at_open_ray_edge (v : ℤ × ℤ) (r : Fin 6) {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (c : Cell) : rayParam v r t ∈ cellRegion c ↔
      c = incidentCell v (r - 1) ∨ c = incidentCell v r := by
  constructor
  · intro hm
    rcases c with ⟨a,b,l⟩
    let p := rayParam v r t
    change p ∈ cellRegion ⟨a,b,l⟩ at hm
    have hmc := hm
    obtain ⟨ha,ha',hb,hb',_⟩ := hmc
    have hp : (v.1:ℝ)-1 < p.1 ∧ p.1 < (v.1:ℝ)+1 ∧
        (v.2:ℝ)-1 < p.2 ∧ p.2 < (v.2:ℝ)+1 := by
      fin_cases r <;> simp [p,rayParam,latticePoint,direction] <;> grind
    obtain ⟨h1,h2,h3,h4⟩ := hp
    have hal : v.1 - 2 < a := by exact_mod_cast (show (v.1 : ℝ)-2 < a by linarith)
    have hau : a < v.1 + 1 := by exact_mod_cast (ha.trans_lt h2)
    have hbl : v.2 - 2 < b := by exact_mod_cast (show (v.2 : ℝ)-2 < b by linarith)
    have hbu : b < v.2 + 1 := by exact_mod_cast (hb.trans_lt h4)
    have ha0 : a = v.1 ∨ a = v.1 - 1 := by omega
    have hb0 : b = v.2 ∨ b = v.2 - 1 := by omega
    clear ha ha' hb hb' h1 h2 h3 h4 hal hau hbl hbu
    rcases ha0 with rfl | rfl <;> rcases hb0 with rfl | rfl <;> cases l <;> fin_cases r <;>
      norm_num [incidentCell, Matrix.cons_val, Fin.isValue] <;>
      simp [p,cellRegion,rayParam,latticePoint,direction, Matrix.cons_val, Fin.isValue] at hm <;>
      grind
  · rintro (rfl | rfl) <;> fin_cases r <;>
      norm_num [incidentCell,cellRegion,rayParam,latticePoint,direction, Matrix.cons_val, Fin.isValue] <;>
      grind

private theorem ray_step_segment (v : ℤ × ℤ) (r : Fin 6) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) :
    rayParam v r a ∈ segment ℝ (latticePoint v) (rayParam v r b) := by
  rw [← rayParam_zero v r, ← image_segment, segment_eq_Icc hb.le]
  exact Set.mem_image_of_mem _ ⟨ha,hab⟩

private theorem ray_of_owner_change {n : ℤ} {P : Fin 3 → Piece} (h : IsPartition n P)
    {v : ℤ × ℤ} (hv : JunctionAt n P (latticePoint v)) {i j : Fin 3} (hij : i ≠ j)
    {r : Fin 6}
    (hpair : (incidentCell v (r-1) ∈ P i ∧ incidentCell v r ∈ P j) ∨
      (incidentCell v (r-1) ∈ P j ∧ incidentCell v r ∈ P i))
    (hopp : ¬ ((incidentCell v (r+3-1) ∈ P i ∧ incidentCell v (r+3) ∈ P j) ∨
      (incidentCell v (r+3-1) ∈ P j ∧ incidentCell v (r+3) ∈ P i))) :
    interface P i j = rayInHex n v r := by
  let K := interface P i j
  let L := gridLine (rayAxis r) (rayOffset v r)
  let p := latticePoint v
  let q := rayParam v r (1/2)
  have hp : p ∈ K := ⟨hv.2 i,hv.2 j⟩
  have hqi : q ∈ interior (hex n) := rayParam_half_interior hv.1 r
  have hq : q ∈ K := by
    have h0 := (cell_at_open_ray_edge v r (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1/2:ℝ)<1)
      (incidentCell v (r-1))).2 (Or.inl rfl)
    have h1 := (cell_at_open_ray_edge v r (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1/2:ℝ)<1)
      (incidentCell v r)).2 (Or.inr rfl)
    rcases hpair with ⟨hi,hj⟩ | ⟨hj,hi⟩
    · exact ⟨Set.mem_iUnion₂.mpr ⟨_,hi,h0⟩, Set.mem_iUnion₂.mpr ⟨_,hj,h1⟩⟩
    · exact ⟨Set.mem_iUnion₂.mpr ⟨_,hi,h1⟩, Set.mem_iUnion₂.mpr ⟨_,hj,h0⟩⟩
  have hpq : p ≠ q := by
    change latticePoint v ≠ rayParam v r (1/2)
    rw [← rayParam_zero v r]
    exact (rayParam_injective v r).ne (by norm_num)
  have hline : K ⊆ L := by
    obtain ⟨a,b,he, hs⟩ := aux_G9_interface_segment h hv hij
    rcases hs with rfl | ⟨e,k,hKL⟩
    · dsimp only [K] at hp hq
      rw [he,segment_same,Set.mem_singleton_iff] at hp hq
      exact (hpq (hp.trans hq.symm)).elim
    · have hp' : p ∈ L := by dsimp only [L]; rw [← range_rayParam]; exact ⟨0,rayParam_zero _ _⟩
      have hq' : q ∈ L := by dsimp only [L]; rw [← range_rayParam]; exact ⟨1/2,rfl⟩
      obtain ⟨hd,hk⟩ := gridLine_eq_of_two_points ⟨hKL hp,hp'⟩ ⟨hKL hq,hq'⟩ hpq
      simpa [L,hd,hk] using hKL
  have hK := (h.1 i).2.inter (h.1 j).2
  have hhex := aux_G9_interface_subset_hex h i j
  have hnneg (t : ℝ) (ht : rayParam v r t ∈ K) : 0 ≤ t := by
    by_contra! hn
    let u := min (-t/2) (1/2)
    have hu : 0 < u := lt_min (by linarith) (by norm_num)
    have hu' : u < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hut : u ≤ -t := (min_le_left _ _).trans (by linarith)
    have he (x : ℝ) : rayParam v (r+3) x = rayParam v r (-x) := by
      simp [rayParam,direction_opposite]
    have huK : rayParam v (r+3) u ∈ K := by
      apply hK.segment_subset hp ht
      have hs := ray_step_segment v (r+3) hu.le hut (by linarith)
      rwa [he (-t), neg_neg] at hs
    obtain ⟨a,ha,ham⟩ := Set.mem_iUnion₂.mp huK.1
    obtain ⟨b,hb,hbm⟩ := Set.mem_iUnion₂.mp huK.2
    have hd := (partition_cells h).1 hij
    have hab : a ≠ b := fun he => Finset.disjoint_left.mp hd ha (he ▸ hb)
    rcases (cell_at_open_ray_edge v _ hu hu' a).1 ham with h0 | h0 <;>
      rcases (cell_at_open_ray_edge v _ hu hu' b).1 hbm with h1 | h1
    · exact hab (h0.trans h1.symm)
    · exact hopp (Or.inl ⟨h0 ▸ ha,h1 ▸ hb⟩)
    · exact hopp (Or.inr ⟨h1 ▸ hb,h0 ▸ ha⟩)
    · exact hab (h0.trans h1.symm)
  let R := rayParam v r '' Set.Ioi (0 : ℝ)
  let D := interior (hex n) ∩ R
  have hD : Convex ℝ D := (aux_G7_convex_hex n).interior.inter ((convex_Ioi _).affine_image _)
  have hclosed : IsClosed K := (polyiamond_closed_solid (h.1 i)).1.inter
    (polyiamond_closed_solid (h.1 j)).1
  have hDsub : D ⊆ K := by
    apply connected_local_cover hD.isPreconnected hclosed ⟨q,⟨hqi,⟨1/2,by norm_num,rfl⟩⟩,hq⟩
    rintro x ⟨⟨hxi,⟨t,ht,rfl⟩⟩,hx⟩
    have hno : ¬ JunctionAt n P (rayParam v r t) := fun hj =>
      ht.ne' ((rayParam_injective v r) ((unique_interior_junction h hj hv).trans
        (rayParam_zero v r).symm))
    obtain ⟨U,ho,hu,he⟩ := aux_G7_local_on_line h hij hx hxi hno hline
    refine ⟨U,ho,hu,?_⟩
    rintro y ⟨hyU,hyI,⟨s,hs,rfl⟩⟩
    have hyL : rayParam v r s ∈ L := by dsimp only [L]; rw [← range_rayParam]; exact Set.mem_range_self _
    have hh : rayParam v r s ∈ U ∩ L := ⟨hyU,hyL⟩
    dsimp only [L] at hh
    rw [← he] at hh
    exact hh.2
  apply Set.Subset.antisymm
  · intro x hx
    have hxL := hline hx
    dsimp only [L] at hxL
    rw [← range_rayParam] at hxL
    obtain ⟨t,rfl⟩ := hxL
    exact ⟨hhex hx,t,hnneg t hx,rfl⟩
  · rintro x ⟨hx,t,ht,rfl⟩
    by_cases ht0 : t = 0
    · simpa [ht0,rayParam_zero] using hp
    · have hxR : rayParam v r t ∈ R := ⟨t,lt_of_le_of_ne ht (Ne.symm ht0),rfl⟩
      have hseg : openSegment ℝ q (rayParam v r t) ⊆ D := fun y hy =>
        ⟨(aux_G7_convex_hex n).openSegment_interior_self_subset_interior hqi hx hy,
          ((convex_Ioi (0:ℝ)).affine_image (rayParam v r)).openSegment_subset
            ⟨1/2,by norm_num,rfl⟩ hxR hy⟩
      apply closure_minimal (hseg.trans hDsub) hclosed
      rw [closure_openSegment]
      exact right_mem_segment ℝ q _

local instance (l : Fin 6 → Fin 3) (i : Fin 3) (r : Fin 6) :
    Decidable (adjacentOwners l i r) := by unfold adjacentOwners; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem sector_transitions :
    ∀ label : Fin 6 → Fin 3,
      (∀ i : Fin 3, ∃ s : Fin 6, ∃ w : Fin 3, ∀ r : Fin 6,
        label r = i ↔ ∃ j : Fin 3, j.val ≤ w.val ∧ r.val = (s.val+j.val)%6) →
      (∀ i : Fin 3, ∃ r : Fin 6, adjacentOwners label i r ∧
        ∀ s : Fin 6, adjacentOwners label i s → s = r) ∧
      ∀ a b c : Fin 6, adjacentOwners label 0 a → adjacentOwners label 1 b →
        adjacentOwners label 2 c →
        (a+3=b ∨ b+3=c ∨ c+3=a) ∨
          (b=a+2 ∧ c=a+4) ∨ (b=a+4 ∧ c=a+2) := by
  decide +kernel

theorem junction_rays {n : ℤ} {P : Fin 3 → Piece} (h : IsPartition n P)
    {v : ℤ × ℤ} (hv : JunctionAt n P (latticePoint v)) :
    ∃ d : Fin 3 → Fin 6, ThreeRays n P v d ∧ (HasOppositeRays d ∨ HasAlternateRays d) := by
  classical
  have hh := (interior_vertex_labels h hv.1).1
  have hchoose (r : Fin 6) : ∃ i : Fin 3, incidentCell v r ∈ P i ∧
      ∀ j : Fin 3, incidentCell v r ∈ P j → j = i := hh r
  choose label hmem huniq using hchoose
  have hlabel (r : Fin 6) (i : Fin 3) : label r = i ↔ incidentCell v r ∈ P i :=
    ⟨fun he => he ▸ hmem r, fun hi => (huniq r i hi).symm⟩
  have hsector (i : Fin 3) : ∃ s : Fin 6, ∃ w : Fin 3, ∀ r : Fin 6,
        label r = i ↔ ∃ j : Fin 3, j.val ≤ w.val ∧ r.val = (s.val+j.val)%6 := by
    obtain ⟨s,w,hpos,hmax,hs⟩ := aux_G9_sector_width h hv i
    refine ⟨s,⟨w-1,by omega⟩,?_⟩
    intro r
    rw [hlabel,hs]
    constructor
    · rintro ⟨j,hj,he⟩
      exact ⟨⟨j,by omega⟩,by dsimp; omega,he⟩
    · rintro ⟨j,hj,he⟩
      exact ⟨j.val,by dsimp at hj; omega,he⟩
  obtain ⟨hexists,hpattern⟩ := sector_transitions label hsector
  choose d hd hdu using hexists
  have hdinj : Function.Injective d := by
    intro i j he
    have hh := hd i
    have hh' := hd j
    rw [he] at hh
    unfold adjacentOwners at hh hh'
    fin_cases i <;> fin_cases j <;> simp at hh hh' ⊢ <;> grind
  have hnext (i : Fin 3) : i ≠ i+1 := by fin_cases i <;> decide
  have hopp (r : Fin 6) : r+3 ≠ r := by fin_cases r <;> decide
  refine ⟨d,⟨hdinj,Equiv.refl _,?_⟩,?_⟩
  · intro i
    apply ray_of_owner_change h hv (hnext i)
    · simpa only [adjacentOwners, hlabel] using hd i
    · intro hc
      have hc' : adjacentOwners label i (d i+3) := by
        simpa only [adjacentOwners, hlabel] using hc
      exact hopp _ (hdu i _ hc')
  · rcases hpattern _ _ _ (hd 0) (hd 1) (hd 2) with (h01 | h12 | h20) | (h1 | h2)
    · exact Or.inl ⟨0,1,h01⟩
    · exact Or.inl ⟨1,2,h12⟩
    · exact Or.inl ⟨2,0,h20⟩
    all_goals
      right
      refine ⟨d 0,?_⟩
      ext r
      have hr : r ∈ Set.range d ↔ r = d 0 ∨ r = d 1 ∨ r = d 2 := by
        constructor
        · rintro ⟨i,rfl⟩
          fin_cases i <;> simp
        · rintro (rfl | rfl | rfl)
          · exact Set.mem_range_self 0
          · exact Set.mem_range_self 1
          · exact Set.mem_range_self 2
      rw [hr]
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      first | (rw [h1.1,h1.2]) | (rw [h2.1,h2.2]; tauto)

end HexD3
