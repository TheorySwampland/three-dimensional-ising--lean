module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval

/-! # Local currents and the finite-volume contact test

The three axes have unit coupling. The conditional numerator is written
with all positive bonds starting in a one-site enlargement of the cube.
This counts every incident bond once. Extra exterior factors are constant
when the interior is filled and do not affect vanishing.
-/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.Conservation.Lattice

abbrev Loc := Fin 3 → ℤ
abbrev State := Loc → Bool
abbrev Reading := State → ℝ

def cube (m : ℕ) : Finset Loc :=
  Fintype.piFinset fun _ => Finset.Icc (-(m : ℤ)) m

def axis (i : Fin 3) : Loc := Pi.single i 1

/-- No dependence outside the specified set. -/
def Reads (S : Finset Loc) (F : Reading) : Prop :=
  ∀ σ τ, (∀ p ∈ S, σ p = τ p) → F σ = F τ

def translate (p : Loc) (F : Reading) : Reading :=
  fun σ => F (fun x => σ (p + x))

def divergence (J : Fin 3 → Reading) : Reading :=
  fun σ => ∑ i, (translate (axis i) (J i) σ - J i σ)

def value (σ : State) (p : Loc) : ℝ := if σ p then 1 else -1

def fill (m : ℕ) (σ : State) (η : ↥(cube m) → Bool) : State :=
  fun p => if hp : p ∈ cube m then η ⟨p, hp⟩ else σ p

def blockWeight (β : ℝ) (m : ℕ) (σ : State) : ℝ :=
  Real.exp (β * ∑ p ∈ cube (m + 1), value σ p * ∑ i : Fin 3, value σ (p + axis i))

/-- Vanishing of the conditional numerator for every exterior pattern. -/
def Contact (β : ℝ) (m : ℕ) (F : Reading) : Prop :=
  ∀ σ : State, ∑ η : ↥(cube m) → Bool, F (fill m σ η) * blockWeight β m (fill m σ η) = 0

def margin (m : ℕ) : ℕ := 8 * (m + 1)

/-- The velocity is constant around each probe site. Different disjoint
neighbourhoods may carry different values. -/
def Flat (r : ℕ) (S : Finset Loc) (v : Loc → ℝ) : Prop :=
  ∀ p ∈ S, ∀ z ∈ cube r, v (p + z) = v p

/-- The finite weighted Ward insertion against an arbitrary local probe. -/
def response (J : Fin 3 → Reading) (G : Reading) (V : Finset Loc) (v : Loc → ℝ) : Reading :=
  fun σ => G σ * ∑ p ∈ V, v p * translate p (divergence J) σ

/-- The finite conditional form of the relative translation test. -/
def RelativeContact : Prop :=
  ∀ {β : ℝ}, 0 < β → ∀ {m : ℕ} {J : Fin 3 → Reading},
    (∀ i, Reads (cube m) (J i)) → Contact β m (divergence J) →
    ∀ {S V : Finset Loc} {G : Reading} {v : Loc → ℝ},
      Reads S G → (∀ p, p ∉ V → v p = 0) → Flat (margin m) S v →
      ∃ L : ℕ, Contact β L (response J G V v)

end StressTensor.IsingIII.Conservation.Lattice
