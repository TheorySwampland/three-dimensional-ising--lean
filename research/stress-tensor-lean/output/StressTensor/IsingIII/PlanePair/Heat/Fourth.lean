module

public import StressTensor.IsingIII.PlanePair.Heat.Weighted
public import UniqueCFT.Conformal.Domain.TraceEstimate
public import UniqueCFT.Conformal.Magnetic.TraceMoment
import IsingI.Auxiliary
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Square-integrable squares of signed sharp-time observations

Adding a nonnegative smooth majorant reduces the general spatial test
to two nonnegative ones. The moment bound is needed only for these
two tests. All statements hold for arbitrary positive-time profiles.
-/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.PlanePair

open MeasureTheory Filter UniqueCFT
open UniqueCFT.Diamond.Domain.Magnetic
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

private theorem majorant (u : Plane.trials) :
    ∃ g : Plane.trials, (∀ q, 0 ≤ g.val q) ∧ ∀ q, 0 ≤ (u + g).val q := by
  obtain ⟨r, B, hu⟩ := Plane.exists_placed u
  let b : ContDiffBump (0 : Plane.Place) := ⟨r, r+1, hu.pos, lt_add_one _⟩
  let g : Plane.trials := ⟨fun q => B * b q, contDiff_const.mul b.contDiff,
    b.hasCompactSupport.mul_left⟩
  have hn : 0 ≤ B := (abs_nonneg _).trans (hu.bounded 0)
  have hg (q) : 0 ≤ g.val q := mul_nonneg hn b.nonneg
  refine ⟨g, hg, ?_⟩
  intro q
  change 0 ≤ u.val q + B * b q
  by_cases hq : u.val q = 0
  · rw [hq, zero_add]
    exact hg q
  rw [b.one_of_mem_closedBall (hu.support q hq), mul_one]
  exact neg_le_iff_add_nonneg'.mp ((neg_le_abs _).trans (hu.bounded _))

private theorem nonnegative_square (hμ : IsSubsequentialScalingLimit ν p a μ)
    {K : CorrelationKernel} (hK : RepresentsSeparatedMoments μ K) (F : Plane.Profile)
    (u : Plane.trials) (hu : ∀ q, 0 ≤ u.val q) :
    WeightedSquare (fun _ => (1 : ℂ)) (F.limit hμ u) := by
  simp only [WeightedSquare, norm_one, mul_one]
  apply (memLp_two_iff_integrable_sq ((Lp.memLp (F.limit hμ u)).aestronglyMeasurable.pow 2)).mpr
  simpa only [Pi.pow_apply, ← pow_mul] using (F.limit_even hμ hK u hu 2).1

/-- A signed spatial trace has finite fourth moment, independent of
any choice of spacetime test extending its section. -/
theorem trace_square (hμ : IsSubsequentialScalingLimit ν p a μ)
    (F : Plane.Profile) (u : Plane.trials) :
    MemLp (fun ω => F.limit hμ u ω ^ 2) 2 μ.toMeasure := by
  obtain ⟨K,hK⟩ := EuclideanField.subsequential_limit_has_correlation_kernel ν p a μ hμ
  obtain ⟨g,hg,hug⟩ := majorant u
  have hh := (nonnegative_square hμ hK F (u + g) hug).sub
    (nonnegative_square hμ hK F g hg) aestronglyMeasurable_const
  rw [(F.regular_radial hμ hK).limit_add, add_sub_cancel_right] at hh
  simpa only [WeightedSquare, norm_one, mul_one] using hh

end StressTensor.IsingIII.PlanePair
