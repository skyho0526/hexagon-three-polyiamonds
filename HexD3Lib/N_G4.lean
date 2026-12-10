module

public import HexD3Lib.Defs
public import HexD3Lib.N_G1
public import HexD3Lib.N_G2
public import HexD3Lib.N_G3

@[expose] public section

namespace HexD3

lemma aux_G4_hex_eq (n : ℤ) : hex n = (hexBounds n).toRegion := by
  ext p
  simp only [hex, hexBounds, GridBounds.toRegion, Set.mem_setOf_eq, Int.cast_neg,
    abs_le, and_assoc]

lemma aux_G4_unique_labels {n : ℤ} {P : Fin 3 → Piece} (h : IsPartition n P)
    {v : ℤ × ℤ} (hv : latticePoint v ∈ interior (hex n)) :
    ∀ d, ∃! i : Fin 3, incidentCell v d ∈ P i := by
  have hv' := hv
  rw [aux_G4_hex_eq, gridBounds_interior] at hv'
  simp only [Set.mem_setOf_eq, hexBounds, latticePoint, Int.cast_neg] at hv'
  have h1 : -n < v.1 := by exact_mod_cast hv'.1
  have h2 : v.1 < n := by exact_mod_cast hv'.2.1
  have h3 : -n < v.2 := by exact_mod_cast hv'.2.2.1
  have h4 : v.2 < n := by exact_mod_cast hv'.2.2.2.1
  have h5 : -n < v.1 + v.2 := by exact_mod_cast hv'.2.2.2.2.1
  have h6 : v.1 + v.2 < n := by exact_mod_cast hv'.2.2.2.2.2
  have hb1 : (-(n : ℝ)) ≤ (v.1 : ℝ) - 1 := by exact_mod_cast (show -n ≤ v.1 - 1 by omega)
  have hb2 : (v.1 : ℝ) + 1 ≤ n := by exact_mod_cast (show v.1 + 1 ≤ n by omega)
  have hb3 : (-(n : ℝ)) ≤ (v.2 : ℝ) - 1 := by exact_mod_cast (show -n ≤ v.2 - 1 by omega)
  have hb4 : (v.2 : ℝ) + 1 ≤ n := by exact_mod_cast (show v.2 + 1 ≤ n by omega)
  have hb5 : (-(n : ℝ)) ≤ (v.1 : ℝ) + (v.2 : ℝ) - 1 := by exact_mod_cast (show -n ≤ v.1 + v.2 - 1 by omega)
  have hb6 : (v.1 : ℝ) + (v.2 : ℝ) + 1 ≤ n := by exact_mod_cast (show v.1 + v.2 + 1 ≤ n by omega)
  have hs : ∀ d, incidentCell v d ∈ cellsInBounds (hexBounds n) := by
    intro d
    apply mem_cellsInBounds_iff.mpr
    intro p hp
    fin_cases d <;> simp [incidentCell, GridBounds.toRegion, hexBounds, cellRegion,
      Fin.isValue, Int.cast_sub] at hp ⊢ <;>
      rcases hp with ⟨h7,h8,h9,h10,h11⟩ <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

  intro d
  have hd : incidentCell v d ∈ Finset.univ.biUnion P := by rw [(partition_cells h).2]; exact hs d
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hd
  refine ⟨i, hi, ?_⟩
  intro j hj
  by_contra hij
  have := (partition_cells h).1 hij
  exact (Finset.disjoint_left.mp this) hj hi

lemma aux_G4_vertex_cell {v : ℤ × ℤ} {c : Cell}
    (h : latticePoint v ∈ cellRegion c) : ∃ d : Fin 6, c = incidentCell v d := by
  rcases v with ⟨x, y⟩
  rcases c with ⟨a, b, l⟩
  simp only [latticePoint, cellRegion, Set.mem_setOf_eq] at h
  have h1 : a ≤ x := by exact_mod_cast h.1
  have h2 : x ≤ a + 1 := by exact_mod_cast h.2.1
  have h3 : b ≤ y := by exact_mod_cast h.2.2.1
  have h4 : y ≤ b + 1 := by exact_mod_cast h.2.2.2.1
  cases l <;> simp only [Bool.false_eq_true, ↓reduceIte, ↓reduceDIte] at h
  · have h5 : a + b + 1 ≤ x + y := by exact_mod_cast h.2.2.2.2
    have hc : (a = x - 1 ∧ b = y) ∨ (a = x - 1 ∧ b = y - 1) ∨
        (a = x ∧ b = y - 1) := by omega
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨1, by simp [incidentCell]⟩
    · exact ⟨3, by simp [incidentCell]⟩
    · exact ⟨5, by simp [incidentCell]⟩
  · have h5 : x + y ≤ a + b + 1 := by exact_mod_cast h.2.2.2.2
    have hc : (a = x ∧ b = y) ∨ (a = x - 1 ∧ b = y) ∨
        (a = x ∧ b = y - 1) := by omega
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨0, by simp [incidentCell]⟩
    · exact ⟨2, by simp [incidentCell]⟩
    · exact ⟨4, by simp [incidentCell]⟩

lemma aux_G4_vertex_owned {S : Piece} {v : ℤ × ℤ} (h : latticePoint v ∈ region S) :
    ∃ d : Fin 6, incidentCell v d ∈ S := by
  simp only [region, Set.mem_iUnion] at h
  obtain ⟨c, hc, hv⟩ := h
  obtain ⟨d, rfl⟩ := aux_G4_vertex_cell hv
  exact ⟨d, hc⟩

lemma aux_G4_incident_vertex (v : ℤ × ℤ) (d : Fin 6) :
    latticePoint v ∈ cellRegion (incidentCell v d) := by
  fin_cases d <;> simp [latticePoint, incidentCell, cellRegion, Int.cast_sub] <;> linarith

lemma aux_G4_vertex_iff {S : Piece} {v : ℤ × ℤ} :
    latticePoint v ∈ region S ↔ ∃ d : Fin 6, incidentCell v d ∈ S := by
  constructor
  · exact aux_G4_vertex_owned
  · rintro ⟨d, hd⟩
    simp only [region, Set.mem_iUnion]
    exact ⟨incidentCell v d, hd, aux_G4_incident_vertex v d⟩

lemma aux_G4_fill_gap {S : Piece} {v : ℤ × ℤ} (hc : Convex ℝ (region S))
    (d : Fin 6) (h₀ : incidentCell v d ∈ S) (h₂ : incidentCell v (d + 2) ∈ S) :
    incidentCell v (d + 1) ∈ S := by
  let a : Point := latticePoint v + direction (d + 1)
  let b : Point := latticePoint v + direction (d + 3)
  have ha : a ∈ region S := by
    simp only [region, Set.mem_iUnion]
    refine ⟨incidentCell v d, h₀, ?_⟩
    fin_cases d <;> simp [a, latticePoint, direction, incidentCell, cellRegion,
      Int.cast_sub, Prod.mk_add_mk] <;> linarith
  have hb : b ∈ region S := by
    simp only [region, Set.mem_iUnion]
    refine ⟨incidentCell v (d + 2), h₂, ?_⟩
    fin_cases d <;> simp [b, latticePoint, direction, incidentCell, cellRegion,
      Int.cast_sub, Prod.mk_add_mk] <;> linarith
  have hm : (2 / 3 : ℝ) • a + (1 / 3 : ℝ) • b ∈ region S :=
    hc ha hb (by norm_num) (by norm_num) (by norm_num)
  have he : (2 / 3 : ℝ) • a + (1 / 3 : ℝ) • b = cellCenter (incidentCell v (d + 1)) := by
    fin_cases d <;> simp [a, b, latticePoint, direction, incidentCell, cellCenter,
      Int.cast_sub, Prod.ext_iff] <;> constructor <;> ring
  rw [he] at hm
  simp only [region, Set.mem_iUnion] at hm
  obtain ⟨c, hcs, hcm⟩ := hm
  have := (cell_self_and_unique (incidentCell v (d + 1))).2 c hcm
  simpa [this] using hcs

lemma aux_G4_opposite_next {S : Piece} {v : ℤ × ℤ} (hc : Convex ℝ (region S))
    (d : Fin 6) (h₀ : incidentCell v d ∈ S) (h₂ : incidentCell v (d + 3) ∈ S) :
    incidentCell v (d + 1) ∈ S := by
  let a : Point := latticePoint v + direction (d + 1)
  let b : Point := latticePoint v + direction (d + 3)
  have ha : a ∈ region S := by
    simp only [region, Set.mem_iUnion]
    refine ⟨incidentCell v d, h₀, ?_⟩
    fin_cases d <;> simp [a, latticePoint, direction, incidentCell, cellRegion,
      Int.cast_sub, Prod.mk_add_mk] <;> linarith
  have hb : b ∈ region S := by
    simp only [region, Set.mem_iUnion]
    refine ⟨incidentCell v (d + 3), h₂, ?_⟩
    fin_cases d <;> simp [b, latticePoint, direction, incidentCell, cellRegion,
      Int.cast_sub, Prod.mk_add_mk] <;> linarith
  have hm : (2 / 3 : ℝ) • a + (1 / 3 : ℝ) • b ∈ region S :=
    hc ha hb (by norm_num) (by norm_num) (by norm_num)
  have he : (2 / 3 : ℝ) • a + (1 / 3 : ℝ) • b = cellCenter (incidentCell v (d + 1)) := by
    fin_cases d <;> simp [a, b, latticePoint, direction, incidentCell, cellCenter,
      Int.cast_sub, Prod.ext_iff] <;> constructor <;> ring
  rw [he] at hm
  simp only [region, Set.mem_iUnion] at hm
  obtain ⟨c, hcs, hcm⟩ := hm
  have := (cell_self_and_unique (incidentCell v (d + 1))).2 c hcm
  simpa [this] using hcs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aux_G4_combinatorial :
    ∀ a b c d e g : Bool,
      let f : Fin 6 → Bool := ![a,b,c,d,e,g]
      (∀ d, f d = true → f (d + 2) = true → f (d + 1) = true) →
      (∀ d, f d = true → f (d + 3) = true → f (d + 1) = true) →
      (∃ d, f d = true) →
      ∃ (start : Fin 6) (width : Fin 7), 1 ≤ width.val ∧
        (width.val ≤ 3 ∨ width.val = 6) ∧
        ∀ d, (f d = true ↔ ∃ j : Fin 6, j.val < width.val ∧ d.val = (start.val + j.val) % 6) := by
  intro a b c d e g
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases g <;> decide +kernel

theorem interior_vertex_labels {n : ℤ} {P : Fin 3 → Piece} (h : IsPartition n P)
    {v : ℤ × ℤ} (hv : latticePoint v ∈ interior (hex n)) :
    (∀ d, ∃! i : Fin 3, incidentCell v d ∈ P i) ∧
    ∀ i, latticePoint v ∈ region (P i) →
      ∃ (start : Fin 6) (width : ℕ), 1 ≤ width ∧ width ≤ 6 ∧
        (width ≤ 3 ∨ width = 6) ∧ Sector (P i) v start width := by
  constructor
  · exact aux_G4_unique_labels h hv
  · intro i hi
    let f : Fin 6 → Bool := fun d => decide (incidentCell v d ∈ P i)
    have hvect : (![f 0, f 1, f 2, f 3, f 4, f 5] : Fin 6 → Bool) = f := by
      funext d
      fin_cases d <;> rfl
    have hc := aux_G4_combinatorial (f 0) (f 1) (f 2) (f 3) (f 4) (f 5)
    dsimp only at hc
    rw [hvect] at hc
    have hgap : ∀ d, f d = true → f (d + 2) = true → f (d + 1) = true := by
      intro d ha hb
      simp only [f, decide_eq_true_eq] at ha hb ⊢
      exact aux_G4_fill_gap (h.1 i).2 d ha hb
    have hopp : ∀ d, f d = true → f (d + 3) = true → f (d + 1) = true := by
      intro d ha hb
      simp only [f, decide_eq_true_eq] at ha hb ⊢
      exact aux_G4_opposite_next (h.1 i).2 d ha hb
    have hnon : ∃ d, f d = true := by
      obtain ⟨d, hd⟩ := aux_G4_vertex_owned hi
      exact ⟨d, by simpa [f] using hd⟩
    obtain ⟨start, width, hw, hw', hs⟩ := hc hgap hopp hnon
    refine ⟨start, width.val, hw, Nat.le_of_lt_succ width.isLt, hw', ?_⟩
    intro d
    have ht := hs d
    simp only [f, decide_eq_true_eq] at ht
    rw [ht]
    constructor
    · rintro ⟨j, hj, he⟩
      exact ⟨j.val, hj, he⟩
    · rintro ⟨j, hj, he⟩
      exact ⟨⟨j, by omega⟩, hj, he⟩

end HexD3
