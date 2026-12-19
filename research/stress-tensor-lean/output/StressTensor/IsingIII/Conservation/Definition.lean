module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi

/-! # Finite slice transfer and local charges

The two coordinates of a site are periodic. A rectangle may cross either
coordinate origin. A local operator acts as the identity on the exterior
tensor factor, including independence from the common exterior spin values.
-/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.Conservation

abbrev Site (N : ℕ) := ZMod N × ZMod N
abbrev Cfg (ι : Type) := ι → Bool
abbrev Op (ι : Type) := Matrix (Cfg ι) (Cfg ι) ℂ

variable {ι : Type} {N : ℕ}

/-- The same local matrix acts on each exterior configuration. -/
def Supported (s : Set ι) (Q : Op ι) : Prop :=
  (∀ x y, ¬ Set.EqOn x y sᶜ → Q x y = 0) ∧
  ∀ x y x' y', Set.EqOn x y sᶜ → Set.EqOn x' y' sᶜ →
    Set.EqOn x x' s → Set.EqOn y y' s → Q x y = Q x' y'

/-- A cyclic interval of at most `r` steps from `a` in the positive direction. -/
def arc (a : ZMod N) (r : ℕ) : Set (ZMod N) :=
  {x | ∃ d : ℕ, d ≤ r ∧ x = a + d}

/-- Every smaller rectangle fits in one of these squares. -/
def box (a : Site N) (r : ℕ) : Set (Site N) :=
  {p | p.1 ∈ arc a.1 r ∧ p.2 ∈ arc a.2 r}

/-- A finite sum with arbitrary complex entries and unrelated locations.
The coefficients of a linear combination are absorbed into its summands. -/
def LocalSum (r : ℕ) (Q : Op (Site N)) : Prop :=
  ∃ (m : ℕ) (a : Fin m → Site N) (A : Fin m → Op (Site N)),
    (∀ j, Supported (box (a j) r) (A j)) ∧ Q = ∑ j, A j

def spin (b : Bool) : ℝ := if b then 1 else -1

/-- The two outgoing bonds at each site count each undirected edge once
when the period exceeds two. -/
def energy [NeZero N] (x : Cfg (Site N)) : ℝ :=
  ∑ p, (spin (x p) * spin (x (p + (1, 0))) +
    spin (x p) * spin (x (p + (0, 1))))

def D [NeZero N] (β : ℝ) : Op (Site N) :=
  Matrix.diagonal fun x => (Real.exp (β * energy x) : ℂ)

/-- Matrix element of the single-site exponential of the spin flip. -/
def field (h : ℝ) (a b : Bool) : ℂ :=
  if a = b then (Real.cosh h : ℂ) else (Real.sinh h : ℂ)

def B [Fintype ι] (h : ℝ) : Op ι :=
  Matrix.of fun x y => ∏ i, field h (x i) (y i)

def U [NeZero N] (β h : ℝ) : Op (Site N) :=
  D β * B h

/-- Rigidity of all finite-range eigenoperators of the slice transfer. -/
def Rigidity : Prop :=
  ∀ {N r : ℕ} [NeZero N], 4 * (r + 3) < N →
    ∀ {β h : ℝ}, β ≠ 0 → h ≠ 0 → ∀ {q : ℂ}, q ≠ 0 →
    ∀ {Q : Op (Site N)}, LocalSum r Q → U β h * Q = q • (Q * U β h) →
      (∃ c : ℂ, Q = c • (1 : Op (Site N))) ∧ (q ≠ 1 → Q = 0)

end StressTensor.IsingIII.Conservation
