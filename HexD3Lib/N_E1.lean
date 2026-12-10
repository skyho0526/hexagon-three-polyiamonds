module

public import HexD3Lib.Defs
public import HexD3Lib.N_S1

@[expose] public section

namespace HexD3

lemma aux_E1_extreme (f : Plane ≃ᵢ Plane) (K : Set Plane) {p : Plane}
    (hp : p ∈ K.extremePoints ℝ) : f p ∈ (f '' K).extremePoints ℝ := by
  let a := f.toRealAffineIsometryEquiv.toAffineEquiv
  refine ⟨⟨p, hp.1, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hseg
  have hh : p ∈ openSegment ℝ x y := by
    have hm : f p ∈ f '' openSegment ℝ x y := by
      have heq : f '' openSegment ℝ x y = openSegment ℝ (f x) (f y) := by
        simpa [a] using (image_openSegment ℝ a.toAffineMap x y)
      rw [heq]
      exact hseg
    obtain ⟨z, hz, he⟩ := hm
    have : z = p := f.injective he
    simpa [this] using hz
  exact congrArg f (hp.2 hx hy hh)

lemma aux_E1_side (f : Plane ≃ᵢ Plane) (K : Set Plane) {p q : Plane}
    (h : IsSide K p q) : IsSide (f '' K) (f p) (f q) := by
  let a := f.toRealAffineIsometryEquiv.toAffineEquiv
  refine ⟨fun he => h.1 (f.injective he), aux_E1_extreme f K h.2.1,
    aux_E1_extreme f K h.2.2.1, ?_⟩
  have heq : f '' segment ℝ p q = segment ℝ (f p) (f q) := by
    simpa [a] using (image_segment ℝ a.toAffineMap p q)
  rw [← heq]
  have hf : f '' frontier K = frontier (f '' K) := by
    simpa using f.toHomeomorph.image_frontier K
  rw [← hf]
  exact Set.image_mono h.2.2.2

theorem side_lengths_congruent {S T : Piece} (h : Congruent S T)
    {l r : Multiset ℝ} (hl : HasSideLengths (region S) l) (hr : HasSideLengths (region T) r) :
    l = r := by
  classical
  obtain ⟨f, hf⟩ := h
  obtain ⟨ls, hls, hll⟩ := hl
  obtain ⟨rs, hrs, hrr⟩ := hr
  have hside (p q : Plane) : IsSide (toPlane '' region S) p q ↔
      IsSide (toPlane '' region T) (f p) (f q) := by
    constructor
    · intro hs
      rw [← hf]
      exact aux_E1_side f _ hs
    · intro hs
      have ht := aux_E1_side f.symm _ hs
      have he : f.symm '' (toPlane '' region T) = toPlane '' region S := by
        rw [← hf, Set.image_image]
        simp
      simpa only [he, IsometryEquiv.symm_apply_apply] using ht
  have himage : ls.image (Sym2.map f) = rs := by
    ext z
    induction z using Sym2.ind with
    | _ p q =>
      obtain ⟨p, rfl⟩ := f.surjective p
      obtain ⟨q, rfl⟩ := f.surjective q
      simp only [Finset.mem_image, ← Sym2.map_mk]
      rw [show (∃ a ∈ ls, Sym2.map f a = Sym2.map f s(p, q)) ↔ s(p, q) ∈ ls by
        constructor
        · rintro ⟨a, ha, he⟩
          have := (Sym2.map.injective f.injective) he
          simpa [this] using ha
        · intro ha
          exact ⟨_, ha, rfl⟩]
      exact (hls p q).trans ((hside p q).trans (hrs (f p) (f q)).symm)
  have hlen : ∀ z : Sym2 Plane, sideLength (Sym2.map f z) = sideLength z := by
    intro z
    induction z using Sym2.ind with
    | _ p q => exact f.dist_eq p q
  calc
    l = ls.val.map sideLength := hll.symm
    _ = (ls.image (Sym2.map f)).val.map sideLength := by
      rw [Finset.image_val_of_injOn (Sym2.map.injective f.injective).injOn, Multiset.map_map]
      exact (Multiset.map_congr rfl (fun z _ => (hlen z).symm))
    _ = r := by rw [himage, hrr]

end HexD3
