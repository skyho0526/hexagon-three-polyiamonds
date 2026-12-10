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

/-- Integer bounds on the three lattice coordinates a, b, and a + b. -/
structure GridBounds where
  aLo : ℤ
  aHi : ℤ
  bLo : ℤ
  bHi : ℤ
  sumLo : ℤ
  sumHi : ℤ

def GridBounds.toRegion (B : GridBounds) : Set Point :=
  {p | (B.aLo : ℝ) ≤ p.1 ∧ p.1 ≤ (B.aHi : ℝ) ∧
       (B.bLo : ℝ) ≤ p.2 ∧ p.2 ≤ (B.bHi : ℝ) ∧
       (B.sumLo : ℝ) ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ (B.sumHi : ℝ)}

def hexBounds (n : ℤ) : GridBounds := ⟨-n, n, -n, n, -n, n⟩

def baseOfSum (c : Cell) : ℤ := c.a + c.b + if c.lower then 0 else 1

def integerInterval (lo hi : ℤ) : Finset ℤ :=
  (Finset.range (hi - lo).toNat).image (fun i : ℕ => lo + (i : ℤ))

/-- All elementary cells whose entire closed triangle is in the strip intersection. -/
def cellsInBounds (B : GridBounds) : Piece :=
  let bases := (integerInterval B.aLo B.aHi ×ˢ integerInterval B.bLo B.bHi) ×ˢ
    (Finset.univ : Finset Bool)
  (bases.image (fun z => Cell.mk z.1.1 z.1.2 z.2)).filter
    (fun c => B.sumLo ≤ baseOfSum c ∧ baseOfSum c + 1 ≤ B.sumHi)

def rowCount (B : GridBounds) (b : ℤ) (lower : Bool) : ℕ :=
  let shift : ℤ := if lower then 0 else 1
  (min B.aHi (B.sumHi - b - shift) - max B.aLo (B.sumLo - b - shift)).toNat

def latticePoint (v : ℤ × ℤ) : Point := (v.1, v.2)

noncomputable def cellCenter (c : Cell) : Point :=
  let u : ℝ := if c.lower then 1 / 3 else 2 / 3
  ((c.a : ℝ) + u, (c.b : ℝ) + u)

def axisCoord (d : Fin 3) (p : Point) : ℝ := ![p.1, p.2, p.1 + p.2] d

def gridLine (d : Fin 3) (k : ℤ) : Set Point := {p | axisCoord d p = k}

def cutSide (d : Fin 3) (k : ℤ) (up : Bool) : Set Point :=
  if up then {p | (k : ℝ) ≤ axisCoord d p} else {p | axisCoord d p ≤ (k : ℝ)}

def gridBoundary : Set Point := ⋃ (d : Fin 3) (k : ℤ), gridLine d k

def direction (d : Fin 6) : Point :=
  ![(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)] d

def incidentCell (v : ℤ × ℤ) (d : Fin 6) : Cell :=
  ![⟨v.1, v.2, true⟩, ⟨v.1 - 1, v.2, false⟩, ⟨v.1 - 1, v.2, true⟩,
    ⟨v.1 - 1, v.2 - 1, false⟩, ⟨v.1, v.2 - 1, true⟩, ⟨v.1, v.2 - 1, false⟩] d

def Sector (S : Piece) (v : ℤ × ℤ) (start : Fin 6) (width : ℕ) : Prop :=
  ∀ d : Fin 6, incidentCell v d ∈ S ↔ ∃ j < width, d.val = (start.val + j) % 6

def interface (P : Fin 3 → Piece) (i j : Fin 3) : Set Point :=
  region (P i) ∩ region (P j)

def JunctionAt (n : ℤ) (P : Fin 3 → Piece) (p : Point) : Prop :=
  p ∈ interior (hex n) ∧ ∀ i, p ∈ region (P i)

def rayInHex (n : ℤ) (v : ℤ × ℤ) (d : Fin 6) : Set Point :=
  hex n ∩ {p | ∃ u : ℝ, 0 ≤ u ∧ p = latticePoint v + u • direction d}

def ThreeRays (n : ℤ) (P : Fin 3 → Piece) (v : ℤ × ℤ) (d : Fin 3 → Fin 6) : Prop :=
  Function.Injective d ∧ ∃ σ : Equiv.Perm (Fin 3),
    ∀ i, interface P (σ i) (σ (i + 1)) = rayInHex n v (d i)

def HasOppositeRays (d : Fin 3 → Fin 6) : Prop := ∃ i j, d i + 3 = d j

def HasAlternateRays (d : Fin 3 → Fin 6) : Prop :=
  ∃ a : Fin 6, Set.range d = {a, a + 2, a + 4}

def rotate60 (p : Point) : Point := (-p.2, p.1 + p.2)

def reflect (p : Point) : Point := (p.1 + p.2, -p.2)

/-- The twelve centered lattice symmetries of the hexagon. -/
def frame (g : Fin 6 × Bool) (p : Point) : Point :=
  (rotate60^[g.1.val]) (if g.2 then reflect p else p)

def capBounds (n s : ℤ) : GridBounds := { hexBounds n with aLo := s }

def tBounds (n s t : ℤ) : Fin 3 → GridBounds :=
  ![capBounds n s,
    { hexBounds n with aHi := s, bHi := t },
    { hexBounds n with aHi := s, bLo := t }]

def parallelBounds (n s u : ℤ) : Fin 3 → GridBounds :=
  ![capBounds n s,
    { hexBounds n with aHi := -u },
    { hexBounds n with aLo := -u, aHi := s }]

def yBounds (n a b : ℤ) : Fin 3 → GridBounds :=
  ![{ hexBounds n with aLo := a, bHi := b },
    { hexBounds n with bLo := b, sumLo := a + b },
    { hexBounds n with aHi := a, sumHi := a + b }]

def boundsPartition (B : Fin 3 → GridBounds) : Fin 3 → Piece :=
  fun i => cellsInBounds (B i)

def CapAt (n : ℤ) (S : Piece) (s : ℤ) : Prop :=
  ∃ g : Fin 6 × Bool, region S = frame g '' (capBounds n s).toRegion

/-- The two distinct pieces isolated by the full chords, with oriented offsets. -/
def FullChords (n : ℤ) (P : Fin 3 → Piece) (s u : ℤ) : Prop :=
  -n < s ∧ s < n ∧ -n < u ∧ u < n ∧
    ∃ σ : Equiv.Perm (Fin 3), CapAt n (P (σ 0)) s ∧ CapAt n (P (σ 1)) u

def TForm (n : ℤ) (P : Fin 3 → Piece) (s t : ℤ) : Prop :=
  |s| < n ∧ |t| < n ∧ |s + t| < n ∧
    ∃ (g : Fin 6 × Bool) (σ : Equiv.Perm (Fin 3)),
      ∀ i, region (P (σ i)) = frame g '' (tBounds n s t i).toRegion

/-- The normalized Y form with apex in the closed first sixty-degree sector. -/
def YForm (n : ℤ) (P : Fin 3 → Piece) (a b : ℤ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ a + b < n ∧
    ∃ (g : Fin 6 × Bool) (σ : Equiv.Perm (Fin 3)),
      ∀ i, region (P (σ i)) = frame g '' (yBounds n a b i).toRegion

def IsSide (K : Set Plane) (p q : Plane) : Prop :=
  p ≠ q ∧ p ∈ K.extremePoints ℝ ∧ q ∈ K.extremePoints ℝ ∧
    segment ℝ p q ⊆ frontier K

noncomputable def sideLength : Sym2 Plane → ℝ :=
  Sym2.lift ⟨dist, dist_comm⟩

def HasSideLengths (K : Set Point) (lengths : Multiset ℝ) : Prop :=
  ∃ sides : Finset (Sym2 Plane),
    (∀ p q, s(p, q) ∈ sides ↔ IsSide (toPlane '' K) p q) ∧
      sides.val.map sideLength = lengths

def lengthsOf (l : List ℤ) : Multiset ℝ :=
  ↑(l.map (fun k => (k : ℝ)))

def tBest (n x : ℤ) : ℤ := (x - n + 2) / 4

def tGap (n x t : ℤ) : ℤ :=
  if 0 ≤ t then gamma n x * |4 * t - (x - n)|
  else gamma n x * (x - n) + 2 * (-t) * (2 * gamma n x + t)

def gapDefect (e d : ℤ) : ℚ :=
  max (d : ℚ) ((3 * (|e| : ℤ) + (d : ℚ)) / 2)

noncomputable def targetValue (n : ℤ) : ℚ :=
  if 4 ≤ n then
    min (min (typeII n (xMinus n)) (typeII n (xPlus n)))
      (typeI n (xMinus n) (xPlus n))
  else typeII n (xMinus n)

def tLowerArea (n s t : ℤ) : ℤ :=
  n ^ 2 + 2 * n * s + 2 * (n + s) * t + if t < 0 then t ^ 2 else 0

def yArea (n a b : ℤ) : Fin 3 → ℤ :=
  ![2 * n ^ 2 - 2 * a * b - 2 * a * n - b ^ 2 + 2 * b * n,
    2 * n ^ 2 + 2 * a * b - 2 * a * n + 2 * b ^ 2 - 4 * b * n,
    2 * n ^ 2 + 4 * a * n - b ^ 2 + 2 * b * n]

def axisLinear (d : Fin 3) : Point →ₗ[ℝ] ℝ :=
  ![LinearMap.fst ℝ ℝ ℝ, LinearMap.snd ℝ ℝ ℝ,
    LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ] d

def gridParam (d : Fin 3) (k : ℤ) : ℝ →ᵃ[ℝ] Point :=
  let origin : Point := ![((k : ℝ), 0), (0, (k : ℝ)), (0, (k : ℝ))] d
  let dir : Point := ![(0, 1), (1, 0), (1, -1)] d
  { toFun := fun t => origin + t • dir
    linear := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight dir
    map_vadd' := by intro p v; simp [add_smul, add_left_comm] }

def gridAxisLo (B : GridBounds) (d : Fin 3) : ℤ :=
  ![B.aLo, B.bLo, B.sumLo] d

def gridAxisHi (B : GridBounds) (d : Fin 3) : ℤ :=
  ![B.aHi, B.bHi, B.sumHi] d

def gridSectionLo (B : GridBounds) (d : Fin 3) (k : ℤ) : ℤ :=
  ![max B.bLo (B.sumLo - k), max B.aLo (B.sumLo - k), max B.aLo (k - B.bHi)] d

def gridSectionHi (B : GridBounds) (d : Fin 3) (k : ℤ) : ℤ :=
  ![min B.bHi (B.sumHi - k), min B.aHi (B.sumHi - k), min B.aHi (k - B.bLo)] d

def gridSideOffset (B : GridBounds) (r : Fin 3 × Bool) : ℤ :=
  if r.2 then gridAxisHi B r.1 else gridAxisLo B r.1

def gridSideWidth (B : GridBounds) (r : Fin 3 × Bool) : ℤ :=
  gridSectionHi B r.1 (gridSideOffset B r) - gridSectionLo B r.1 (gridSideOffset B r)

def gridSideIndices : List (Fin 3 × Bool) :=
  [(0, false), (0, true), (1, false), (1, true), (2, false), (2, true)]

def gridSideLengths (B : GridBounds) : List ℤ :=
  (gridSideIndices.map (gridSideWidth B)).filter (fun w => 0 < w)

def cellBounds (c : Cell) : GridBounds :=
  ⟨c.a, c.a + 1, c.b, c.b + 1, baseOfSum c, baseOfSum c + 1⟩

def GridBounds.inter (B C : GridBounds) : GridBounds :=
  ⟨max B.aLo C.aLo, min B.aHi C.aHi, max B.bLo C.bLo, min B.bHi C.bHi,
    max B.sumLo C.sumLo, min B.sumHi C.sumHi⟩

def rayAxis (d : Fin 6) : Fin 3 := ![1, 0, 2, 1, 0, 2] d

def rayOffset (v : ℤ × ℤ) (d : Fin 6) : ℤ :=
  ![v.1, v.2, v.1 + v.2] (rayAxis d)

def rayParam (v : ℤ × ℤ) (d : Fin 6) : ℝ →ᵃ[ℝ] Point :=
  { toFun := fun t => latticePoint v + t • direction d
    linear := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (direction d)
    map_vadd' := by intro p w; simp [add_smul, add_left_comm] }

def adjacentOwners (label : Fin 6 → Fin 3) (i : Fin 3) (r : Fin 6) : Prop :=
  (label (r - 1) = i ∧ label r = i + 1) ∨
    (label (r - 1) = i + 1 ∧ label r = i)

def frameLattice (g : Fin 6 × Bool) (v : ℤ × ℤ) : ℤ × ℤ :=
  ((fun p : ℤ × ℤ => (-p.2, p.1 + p.2))^[g.1.val])
    (if g.2 then (v.1 + v.2, -v.2) else v)

def frameDirection (g : Fin 6 × Bool) (d : Fin 6) : Fin 6 :=
  if g.2 then g.1 - d else g.1 + d

end HexD3
