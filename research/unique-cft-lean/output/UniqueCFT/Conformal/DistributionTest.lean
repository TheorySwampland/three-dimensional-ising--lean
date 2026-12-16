module

public import UniqueCFT.Conformal.InfinitesimalTime

/-! Weak Ward identities for compactly supported magnetic tests. The
characteristic-functional argument gives a sum of mixed moments with one
insertion varied. The corresponding kernel identity uses only products
of tests in disjoint time regions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open MeasureTheory

variable {n : ℕ}

/-- No insertion time is shared by two closed test supports. -/
def TimeSeparatedTest (f : Fin n → RealTest) : Prop :=
  Pairwise fun i j =>
    ∀ x ∈ tsupport (f i : Point 2 → ℝ), ∀ y ∈ tsupport (f j : Point 2 → ℝ), x 0 ≠ y 0

/-- The variation of a magnetic test includes the Jacobian in dimension three. -/
def timeWardVariation (Δ : ℝ) (f : RealTest) (x : Point 2) : ℝ :=
  -fderiv ℝ f x (wardVector (Pi.single 0 1) x) + 2 * (Δ - 3) * x 0 * f x

/-- The sum of mixed moments with one varied insertion vanishes.
The Schwartz representative of the variation is quantified explicitly. -/
def SmearedTimeWardAt (Δ : ℝ) (μ : FieldLaw) (n : ℕ) : Prop :=
  ∀ f : Fin n → RealTest, (∀ i, HasCompactSupport (f i : Point 2 → ℝ)) →
    TimeSeparatedTest f → ∀ g : Fin n → RealTest,
    (∀ i x, g i x = timeWardVariation Δ (f i) x) →
    ∑ i, mixedMoment μ (Function.update f i (g i)) = 0

/-- The smeared Ward identities of all orders. -/
def SmearedTimeWard (Δ : ℝ) (μ : FieldLaw) : Prop :=
  ∀ n, SmearedTimeWardAt Δ μ n

/-- Product of independent test functions on the joint configuration space. -/
def wardProduct (f : Fin n → RealTest) (x : Config 2 n) : ℝ := ∏ i, f i (x i)

/-- The variation of a joint test under the simultaneous special conformal flow. -/
def jointWardVariation (Δ : ℝ) (F : Config 2 n → ℝ) (x : Config 2 n) : ℝ :=
  -fderiv ℝ F x (fun i => wardVector (Pi.single 0 1) (x i)) +
    (2 * (Δ - 3) * ∑ i, x i 0) * F x

/-- Weak kernel equation tested only against compact products in disjoint time regions. -/
def WeakTimeWardAt (Δ : ℝ) (K : CorrelationKernel) (n : ℕ) : Prop :=
  ∀ f : Fin n → RealTest, (∀ i, HasCompactSupport (f i : Point 2 → ℝ)) →
    TimeSeparatedTest f →
    (∫ x, K n x * jointWardVariation Δ (wardProduct f) x) = 0

/-- The weak kernel identities of all orders. -/
def WeakTimeWard (Δ : ℝ) (K : CorrelationKernel) : Prop :=
  ∀ n, WeakTimeWardAt Δ K n

end UniqueCFT
end
