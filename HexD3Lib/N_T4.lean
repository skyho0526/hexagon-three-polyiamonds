module

public import HexD3Lib.Defs
public import HexD3Lib.N_T1
public import HexD3Lib.N_T2
public import HexD3Lib.N_T3

@[expose] public section

namespace HexD3

-- T4
theorem t_relaxed_lower {n x t : ℤ} {P : Fin 3 → Piece} (h : IsPartition n P)
    (hx : n < x) (hxn : x < 2 * n) (ht : TForm n P (2 * n - x) t) :
    typeII n x ≤ (defect P : ℚ) := by
  have htn : -n < t := (abs_lt.mp ht.2.1).1
  have htx : t < x - n := by
    have hs := (abs_lt.mp ht.2.2.1).2
    omega
  have hd : ((gamma n x * rho n x : ℤ) : ℚ) ≤ (tGap n x t : ℚ) := by
    exact_mod_cast (best_tGap hx hxn).2.2.2 t htn htx
  rw [t_defect_formula h hx hxn ht]
  unfold typeII gapDefect
  exact max_le_max hd (by linarith)

theorem t_best_defect {n x : ℤ} (hx : n < x) (hxn : x < 2 * n) :
    (defect (boundsPartition (tBounds n (2 * n - x) (tBest n x))) : ℚ) = typeII n x := by
  have hb := best_tGap hx hxn
  have hn : 0 < n := by omega
  have hp := t_partition hx hxn (t := tBest n x) (by omega) hb.2.1
  rw [t_defect_formula hp.1 hx hxn hp.2, hb.2.2.1]
  rfl

end HexD3
