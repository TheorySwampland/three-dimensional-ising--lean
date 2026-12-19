module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-! The regularity data at a spacelike side of the integration cylinder.
A single punctured limit expresses equality of the two distributional
traces. No value on the diameter itself is prescribed. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Side

open Filter MeasureTheory Complex
open scoped Topology SchwartzMap

/-- The two open half disks, with the real diameter removed. -/
def offAxis (R : ℝ) : Set ℂ := {z | ‖z‖ < R ∧ z.im ≠ 0}

theorem isOpen_offAxis (R : ℝ) : IsOpen (offAxis R) :=
  (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_ne_fun continuous_im continuous_const)

/-- The branch values can grow by any fixed inverse power of the
distance to the edge. Their limits agree only after testing in time. -/
structure Regular (G : ℂ → ℂ) (R : ℝ) : Prop where
  pos : 0 < R
  growth : ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ z : ℂ, ‖z‖ < R → z.im ≠ 0 →
    ‖G z‖ ≤ C * (|z.im| ^ N)⁻¹
  boundary : ∃ L : 𝓢(ℝ, ℂ) →L[ℝ] ℂ, ∀ ψ : 𝓢(ℝ, ℂ), HasCompactSupport ⇑ψ →
    (∀ t ∈ tsupport ⇑ψ, |t| < R) →
    Tendsto (fun ε : ℝ => ∫ t : ℝ, G ((t : ℂ) + ε * I) * ψ t) (𝓝[≠] 0) (𝓝 (L ψ))

theorem holomorphic_of_deriv {F G : ℂ → ℂ} {R : ℝ}
    (hd : ∀ z : ℂ, ‖z‖ < R → z.im ≠ 0 → HasDerivAt F (G z) z) :
    DifferentiableOn ℂ G (offAxis R) := by
  have hf : DifferentiableOn ℂ F (offAxis R) :=
    fun z hz => (hd z hz.1 hz.2).differentiableAt.differentiableWithinAt
  exact (hf.deriv (isOpen_offAxis R)).congr fun z hz => (hd z hz.1 hz.2).deriv.symm

end StressTensor.IsingIII.WardCharge.Observable.Local.Side
end
