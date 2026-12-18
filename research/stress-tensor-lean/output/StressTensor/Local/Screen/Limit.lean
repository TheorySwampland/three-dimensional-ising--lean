module

public import StressTensor.Local.Screen.Thermodynamic
import Mathlib.Topology.Order.LiminfLimsup

/-! Choose a measurable cost by a pointwise lower limit. Every finite
box bound is simultaneous over tests, so the subsequence may depend on
the reported data without any selection of observables. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Screen

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Filter MeasureTheory UniqueCFT.Mixing
open scoped Topology

variable (D : Finset Site) (b : Site → ℝ) (o : Site) (r R : ℕ)

/-- The error of the given annulus in the thermodynamic state. -/
def residual (y : Affine.Space D) : ℝ := liminf (fun n => cost D b o r R n y) atTop

theorem measurable_residual : Measurable (residual D b o r R) :=
  Measurable.liminf (measurable_cost D b o r R)

theorem residual_congr (hr : r < R) {b' : Site → ℝ} {y y' : Affine.Space D}
    (he : ∀ j : ↥D, r < latticeRadius (j.val - o) → latticeRadius (j.val - o) < R →
      b j.val * y j = b' j.val * y' j) :
    residual D b o r R y = residual D b' o r R y' :=
  congrArg (fun f : ℕ → ℝ => liminf f atTop) (funext (cost_congr D b o r R hr he))

variable {o r R} {L : ℝ}

theorem residual_seq (hr : r < R) (hL : ∀ n y, cost D b o r R n y ≤ L) (y : Affine.Space D) :
    ∃ ψ : ℕ → ℕ, Tendsto (fun n => cost D b o r R (ψ n) y) atTop
      (𝓝 (residual D b o r R y)) ∧ Tendsto ψ atTop atTop := by
  let f := fun n => cost D b o r R n y
  have hu : IsBoundedUnder (· ≤ ·) atTop f :=
    isBoundedUnder_of_eventually_le (.of_forall fun n => hL n y)
  have hl : IsBoundedUnder (· ≥ ·) atTop f :=
    isBoundedUnder_of_eventually_ge (.of_forall fun n => cost_nonneg D b o r R hr n y)
  exact exists_seq_tendsto_liminf hu.isCoboundedUnder_ge hl

theorem residual_bounds (hr : r < R) (hL : ∀ n y, cost D b o r R n y ≤ L) (y : Affine.Space D) :
    0 ≤ residual D b o r R y ∧ residual D b o r R y ≤ L := by
  obtain ⟨ψ, hψ, _⟩ := residual_seq D b hr hL y
  exact ⟨ge_of_tendsto hψ (.of_forall fun n => cost_nonneg D b o r R hr (ψ n) y),
    le_of_tendsto hψ (.of_forall fun n => hL (ψ n) y)⟩

variable (ν : CriticalState) {I T : Finset Site}

/-- Signed covariance inequality. One residual handles every pair of
spin observables supported inside and outside the two surfaces. -/
theorem signed_bound (hr : r < R) (hL : ∀ n y, cost D b o r R n y ≤ L)
    (hI : ∀ x ∈ I, latticeRadius (x - o) ≤ r)
    (hT : ∀ x ∈ T, R ≤ latticeRadius (x - o))
    (y : Affine.Space D) {F G : SpinConfiguration → ℝ} (hF : SpinLocal I F) (hG : SpinLocal T G) :
    let w := likelihood D b y
    |(∫ σ, F σ * G σ * w σ ∂ν.val.toMeasure) * (∫ σ, w σ ∂ν.val.toMeasure) -
      (∫ σ, F σ * w σ ∂ν.val.toMeasure) * (∫ σ, G σ * w σ ∂ν.val.toMeasure)| ≤
      Real.exp L * residual D b o r R y * (∫ σ, |F σ| * w σ ∂ν.val.toMeasure) *
        (∫ σ, |G σ| * w σ ∂ν.val.toMeasure) := by
  obtain ⟨ψ, hψ, hψ'⟩ := residual_seq D b hr hL y
  have hFG : SpinLocal (I ∪ T) (fun σ => F σ * G σ) :=
    (hF.mono Finset.subset_union_left).mul (hG.mono Finset.subset_union_right)
  have hl := (((weighted_tendsto ν D b y hFG).mul (boxDensity_tendsto ν D b y)).sub
    ((weighted_tendsto ν D b y hF).mul (weighted_tendsto ν D b y hG))).abs
  exact le_of_tendsto_of_tendsto (hl.comp hψ')
    (((hψ.const_mul (Real.exp L)).mul ((weighted_tendsto ν D b y hF.abs).comp hψ')).mul
      ((weighted_tendsto ν D b y hG.abs).comp hψ'))
    (.of_forall fun n => finite_bound D b hr hI hT (ψ n) y (hL _ _) hF hG)

theorem relative_bound (hr : r < R) (hL : ∀ n y, cost D b o r R n y ≤ L)
    (hI : ∀ x ∈ I, latticeRadius (x - o) ≤ r)
    (hT : ∀ x ∈ T, R ≤ latticeRadius (x - o)) :
    RelativeBound ν D b I T (fun y => Real.exp L * residual D b o r R y) := by
  intro y F G hF hG hpos
  simpa only [abs_of_nonneg (hpos _)] using signed_bound D b ν hr hL hI hT y hF hG

end StressTensor.Local.Screen
end
