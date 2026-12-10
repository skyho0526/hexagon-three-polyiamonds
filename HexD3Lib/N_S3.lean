module

public import HexD3Lib.Defs
public import HexD3Lib.N_G3
public import HexD3Lib.N_S2

@[expose] public section

namespace HexD3

theorem area_of_frame_image {g : Fin 6 × Bool} {S T : Piece}
    (h : region S = frame g '' region T) : area S = area T := by
  obtain ⟨e, he⟩ := frame_cell_equiv g
  have hreg : region (T.image e) = frame g '' region T := by
    simp only [region, Set.image_iUnion]
    ext p
    simp only [Finset.mem_image, Set.mem_iUnion, exists_prop, Set.mem_image]
    constructor
    · rintro ⟨c, ⟨d, hd, rfl⟩, hp⟩
      rw [← he d] at hp
      exact ⟨d, hd, hp⟩
    · rintro ⟨c, hc, hp⟩
      change p ∈ frame g '' cellRegion c at hp
      rw [he c] at hp
      exact ⟨e c, ⟨c, hc, rfl⟩, hp⟩
  have hs : S = T.image e := region_injective (h.trans hreg.symm)
  subst S
  exact Finset.card_image_of_injective T e.injective

theorem same_offset_congruent {n s : ℤ} {S T : Piece}
    (hS : CapAt n S s) (hT : CapAt n T s) : Congruent S T := by
  obtain ⟨g, hg⟩ := hS
  obtain ⟨h, hh⟩ := hT
  obtain ⟨f, hf⟩ := frame_isometries g
  obtain ⟨j, hj⟩ := frame_isometries h
  refine ⟨f.symm.trans j, ?_⟩
  rw [hg, hh]
  ext x
  simp only [Set.mem_image]
  constructor
  · rintro ⟨y, ⟨p, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩
    refine ⟨frame h q, ⟨q, hq, rfl⟩, ?_⟩
    simp [IsometryEquiv.trans_apply, ← hf q, hj q]
  · rintro ⟨p, ⟨q, hq, rfl⟩, rfl⟩
    refine ⟨toPlane (frame g q), ⟨frame g q, ⟨q, hq, rfl⟩, rfl⟩, ?_⟩
    simp [IsometryEquiv.trans_apply, ← hf q, hj q]

theorem normalize_chord_side (n k : ℤ) (d : Fin 3) (up : Bool)
    (hlo : -n < k) (hhi : k < n) :
    ∃ g : Fin 6 × Bool,
      hex n ∩ cutSide d k up = frame g '' (capBounds n (if up then k else -k)).toRegion := by
  let r : Fin 6 := (if up then (![0, 2, 1] : Fin 3 → Fin 6)
    else (![3, 5, 4] : Fin 3 → Fin 6)) d
  let g : Fin 6 × Bool := (r, false)
  have hcoord (p : Point) :
      axisCoord d (frame g p) = if up then p.1 else -p.1 := by
    fin_cases d <;> cases up <;>
      simp [g, r, frame, axisCoord, rotate60, Function.iterate_succ_apply] <;> ring
  have hcap (p : Point) :
      p ∈ (capBounds n (if up then k else -k)).toRegion ↔
        p ∈ hex n ∧ frame g p ∈ cutSide d k up := by
    have hl : -(n : ℝ) < k := by exact_mod_cast hlo
    have hh : (k : ℝ) < n := by exact_mod_cast hhi
    cases b : up <;>
      simp [capBounds, hexBounds, GridBounds.toRegion, hex, cutSide, hcoord, b, abs_le] <;>
      (constructor
       · rintro ⟨_, _, _, _, _, _⟩
         refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;> linarith
       · rintro ⟨⟨⟨_, _⟩, ⟨_, _⟩, _, _⟩, _⟩
         refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith)
  refine ⟨g, ?_⟩
  ext p
  constructor
  · rintro ⟨hp, hc⟩
    have hm : p ∈ frame g '' hex n := by rwa [frame_hex]
    obtain ⟨q, hq, rfl⟩ := hm
    exact ⟨q, (hcap q).2 ⟨hq, hc⟩, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨hq, hc⟩ := (hcap q).1 hq
    exact ⟨frame_hex g n ▸ Set.mem_image_of_mem _ hq, hc⟩

theorem aux_S3_counterexample :
    ¬ (∃ g : Fin 6 × Bool,
      hex 1 ∩ cutSide 0 (-2) true = frame g '' (capBounds 1 (-2)).toRegion) := by
  intro ⟨⟨r, b⟩, h⟩
  have hp : ((-2 : ℝ), (1 : ℝ)) ∈ (capBounds 1 (-2)).toRegion := by
    norm_num [capBounds, hexBounds, GridBounds.toRegion]
  have hm : frame (r, b) ((-2 : ℝ), (1 : ℝ)) ∈ hex 1 := by
    have : frame (r, b) ((-2 : ℝ), (1 : ℝ)) ∈
        frame (r, b) '' (capBounds 1 (-2)).toRegion := ⟨_, hp, rfl⟩
    rw [← h] at this
    exact this.1
  fin_cases r <;> cases b <;>
    norm_num [frame, rotate60, reflect, Function.iterate_succ_apply, hex] at hm

end HexD3
