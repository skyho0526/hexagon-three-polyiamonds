module

public import Mathlib

@[expose] public section

namespace HexD3

/-- Oblique coordinates in the basis of two unit vectors at sixty degrees. -/
abbrev Point := ℝ × ℝ

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Convert oblique coordinates to orthonormal Euclidean coordinates. -/
noncomputable def toPlane (p : Point) : Plane :=
  WithLp.toLp 2 ![p.1 + p.2 / 2, (Real.sqrt 3 / 2) * p.2]

/-- One of the two elementary triangles of the lattice parallelogram at (a,b). -/
structure Cell where
  a : ℤ
  b : ℤ
  lower : Bool
  deriving DecidableEq

/-- The closed elementary triangle, including its edges and vertices. -/
def cellRegion (c : Cell) : Set Point :=
  {p | (c.a : ℝ) ≤ p.1 ∧ p.1 ≤ (c.a : ℝ) + 1 ∧
       (c.b : ℝ) ≤ p.2 ∧ p.2 ≤ (c.b : ℝ) + 1 ∧
       if c.lower then p.1 + p.2 ≤ (c.a : ℝ) + (c.b : ℝ) + 1
       else (c.a : ℝ) + (c.b : ℝ) + 1 ≤ p.1 + p.2}

abbrev Piece := Finset Cell

def region (S : Piece) : Set Point := ⋃ c ∈ S, cellRegion c

def IsPolyiamond (S : Piece) : Prop := S.Nonempty ∧ Convex ℝ (region S)

def hex (n : ℤ) : Set Point :=
  {p | |p.1| ≤ (n : ℝ) ∧ |p.2| ≤ (n : ℝ) ∧ |p.1 + p.2| ≤ (n : ℝ)}

/-- A plane isometry may reverse orientation. -/
def Congruent (S T : Piece) : Prop :=
  ∃ f : Plane ≃ᵢ Plane, f '' (toPlane '' region S) = toPlane '' region T

def IsPartition (n : ℤ) (P : Fin 3 → Piece) : Prop :=
  (∀ i, IsPolyiamond (P i)) ∧
    (⋃ i, region (P i)) = hex n ∧
    Pairwise (fun i j => Disjoint (interior (region (P i))) (interior (region (P j))))

def Admissible (n : ℤ) (P : Fin 3 → Piece) : Prop :=
  IsPartition n P ∧ Pairwise (fun i j => ¬ Congruent (P i) (P j))

def area (S : Piece) : ℕ := S.card

def spread {α : Type*} [LinearOrder α] [Sub α] (a b c : α) : α :=
  max (max a b) c - min (min a b) c

def defect (P : Fin 3 → Piece) : ℕ :=
  spread (area (P 0)) (area (P 1)) (area (P 2))

/-- Optimize over integer defects first, and then embed into extended rationals. -/
noncomputable def D3 (n : ℤ) : WithTop ℚ :=
  WithTop.map (fun d : ℕ => (d : ℚ))
    (sInf {d : WithTop ℕ | ∃ P : Fin 3 → Piece, Admissible n P ∧ d = ↑(defect P)})

noncomputable def xMinus (n : ℤ) : ℤ := ⌊(n : ℝ) * Real.sqrt 3⌋

noncomputable def xPlus (n : ℤ) : ℤ := xMinus n + 1

def err (n x : ℤ) : ℤ := x ^ 2 - 3 * n ^ 2

def gamma (n x : ℤ) : ℤ := 3 * n - x

/-- Distance from x - n to the closest multiple of four. -/
def rho (n x : ℤ) : ℤ :=
  let r := (x - n) % 4
  min r (4 - r)

def typeII (n x : ℤ) : ℚ :=
  let d : ℚ := (gamma n x * rho n x : ℤ)
  max d ((3 * (|err n x| : ℤ) + d) / 2)

def typeI (n x y : ℤ) : ℚ :=
  (spread (x ^ 2 - n ^ 2) (y ^ 2 - n ^ 2) (8 * n ^ 2 - x ^ 2 - y ^ 2) : ℤ)

/-- the exact formula for the minimum defect of a partition of a hexagon into three non-congruent convex polyiamonds (a conjecture of Roldán). See the module docstring and `README.md` for the informal account. -/
theorem hex_three_piece_min_defect (n : ℤ) (hn : 2 ≤ n) :
    D3 n = ↑(if 4 ≤ n then
      min (min (typeII n (xMinus n)) (typeII n (xPlus n)))
        (typeI n (xMinus n) (xPlus n))
      else typeII n (xMinus n)) := by
  sorry

end HexD3
