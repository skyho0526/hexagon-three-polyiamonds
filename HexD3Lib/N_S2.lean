module

public import HexD3Lib.Defs
public import HexD3Lib.N_S1

@[expose] public section

namespace HexD3

def aux_S2_inv (g : Fin 6 × Bool) : Fin 6 × Bool :=
  (if g.2 then g.1 else (![0, 5, 4, 3, 2, 1] : Fin 6 → Fin 6) g.1, g.2)

lemma aux_S2_inverse (g : Fin 6 × Bool) (p : Point) :
    frame (aux_S2_inv g) (frame g p) = p ∧ frame g (frame (aux_S2_inv g) p) = p := by
  rcases g with ⟨i, b⟩
  fin_cases i <;> cases b <;>
    simp [aux_S2_inv, frame, reflect, rotate60, Function.iterate_succ_apply, Prod.ext_iff] <;> ring

lemma aux_S2_hex_mem (g : Fin 6 × Bool) (n : ℤ) (p : Point) :
    p ∈ hex n → frame g p ∈ hex n := by
  rcases g with ⟨i, b⟩
  fin_cases i <;> cases b <;>
    simp only [hex, Set.mem_setOf_eq, abs_le] <;>
    simp [frame, reflect, rotate60, Function.iterate_succ_apply] <;> intros
  all_goals
    repeat' apply And.intro
    all_goals linarith

lemma aux_S2_sq (g : Fin 6 × Bool) (p q : Point) :
    ((frame g p).1 - (frame g q).1)^2 +
    ((frame g p).1 - (frame g q).1) * ((frame g p).2 - (frame g q).2) +
    ((frame g p).2 - (frame g q).2)^2 =
    (p.1-q.1)^2 + (p.1-q.1)*(p.2-q.2) + (p.2-q.2)^2 := by
  rcases g with ⟨i, b⟩
  fin_cases i <;> cases b <;> simp [frame, reflect, rotate60, Function.iterate_succ_apply] <;> ring

theorem frame_isometries (g : Fin 6 × Bool) :
    ∃ f : Plane ≃ᵢ Plane, ∀ p, f (toPlane p) = toPlane (frame g p) := by
  obtain ⟨e, he⟩ := toPlane_linearEquiv
  have he' (p : Point) : e p = toPlane p := congrFun he p
  let E : Point ≃ Point := ⟨frame g, frame (aux_S2_inv g),
    fun p => (aux_S2_inverse g p).1, fun p => (aux_S2_inverse g p).2⟩
  let F : Plane ≃ Plane := e.symm.toEquiv.trans (E.trans e.toEquiv)
  have hF (p : Point) : F (toPlane p) = toPlane (frame g p) := by
    simp [F, E, ← he']
  have hdist (x y : Plane) : dist (F x) (F y) = dist x y := by
    obtain ⟨p, rfl⟩ := e.surjective x
    obtain ⟨q, rfl⟩ := e.surjective y
    rw [he', he', hF, hF]
    have h := aux_S2_sq g p q
    have hs := plane_sqdist (frame g p) (frame g q)
    have ht := plane_sqdist p q
    have hp : 0 ≤ dist (toPlane (frame g p)) (toPlane (frame g q)) := dist_nonneg
    have hq : 0 ≤ dist (toPlane p) (toPlane q) := dist_nonneg
    nlinarith
  refine ⟨⟨F, Isometry.of_dist_eq hdist⟩, ?_⟩
  exact hF

theorem frame_hex (g : Fin 6 × Bool) (n : ℤ) : frame g '' hex n = hex n := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact aux_S2_hex_mem g n q hq
  · intro hp
    refine ⟨frame (aux_S2_inv g) p, aux_S2_hex_mem _ _ _ hp, ?_⟩
    exact (aux_S2_inverse g p).2

def aux_S2_rotCell : Cell ≃ Cell where
  toFun c := ⟨-c.b-1, c.a+c.b + (if c.lower then 0 else 1), !c.lower⟩
  invFun c := ⟨c.a+c.b+(if c.lower then 0 else 1), -c.a-1, !c.lower⟩
  left_inv c := by cases c with | mk a b l => cases l <;> simp <;> congr 1 <;> omega
  right_inv c := by cases c with | mk a b l => cases l <;> simp <;> congr 1 <;> omega

def aux_S2_refCell : Cell ≃ Cell where
  toFun c := ⟨c.a+c.b+(if c.lower then 0 else 1), -c.b-1, !c.lower⟩
  invFun c := ⟨c.a+c.b+(if c.lower then 0 else 1), -c.b-1, !c.lower⟩
  left_inv c := by cases c with | mk a b l => cases l <;> simp <;> congr 1 <;> omega
  right_inv c := by cases c with | mk a b l => cases l <;> simp <;> congr 1 <;> omega

lemma aux_S2_rot_mem (c : Cell) (p : Point) :
    rotate60 p ∈ cellRegion (aux_S2_rotCell c) ↔ p ∈ cellRegion c := by
  rcases c with ⟨a,b,l⟩
  cases l <;> simp only [cellRegion, Set.mem_setOf_eq, aux_S2_rotCell, Equiv.coe_fn_mk,
    Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, if_true, if_false, rotate60, Prod.fst, Prod.snd,
    Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_one, Int.cast_zero] <;>
    constructor <;> intro h <;> rcases h with ⟨h1,h2,h3,h4,h5⟩ <;>
    refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

lemma aux_S2_ref_mem (c : Cell) (p : Point) :
    reflect p ∈ cellRegion (aux_S2_refCell c) ↔ p ∈ cellRegion c := by
  rcases c with ⟨a,b,l⟩
  cases l <;> simp only [cellRegion, Set.mem_setOf_eq, aux_S2_refCell, Equiv.coe_fn_mk,
    Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, if_true, if_false, reflect, Prod.fst, Prod.snd,
    Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_one, Int.cast_zero] <;>
    constructor <;> intro h <;> rcases h with ⟨h1,h2,h3,h4,h5⟩ <;>
    refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

lemma aux_S2_iter_mem (k : ℕ) (c : Cell) (p : Point) :
    (rotate60^[k]) p ∈ cellRegion ((aux_S2_rotCell ^ k) c) ↔ p ∈ cellRegion c := by
  induction k generalizing c p with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Equiv.Perm.coe_pow, Function.iterate_succ_apply,
      ← Equiv.Perm.coe_pow, ih, aux_S2_rot_mem]

theorem frame_cell_equiv (g : Fin 6 × Bool) :
    ∃ e : Cell ≃ Cell, ∀ c, frame g '' cellRegion c = cellRegion (e c) := by
  let e : Cell ≃ Cell := (if g.2 then aux_S2_refCell else Equiv.refl Cell).trans
    (aux_S2_rotCell ^ g.1.val)
  have hm (c : Cell) (p : Point) : frame g p ∈ cellRegion (e c) ↔ p ∈ cellRegion c := by
    simp only [frame, e, Equiv.trans_apply, aux_S2_iter_mem]
    cases h : g.2 <;> simp [h, aux_S2_ref_mem]
  refine ⟨e, ?_⟩
  intro c
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (hm c q).2 hq
  · intro hp
    refine ⟨frame (aux_S2_inv g) p, ?_, (aux_S2_inverse g p).2⟩
    apply (hm c _).1
    rw [(aux_S2_inverse g p).2]
    exact hp

end HexD3
