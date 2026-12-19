module

public import StressTensor.IsingIII.Tilt.Tube.Real
public import StressTensor.IsingIII.Tilt.Channel.Basic
public import StressTensor.IsingIII.Tilt.Boost.Basic
public import StressTensor.IsingIII.OPE.Buffered.Tube.Order.Basic
import Mathlib.Analysis.Complex.CauchyIntegral

/-! A common complex rapidity disk for the finite expansion of a word.
The transformed point only needs to stay inside the forward tube.
In particular no separation-dependent analytic radius is imposed on
the coefficients. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Tilt

open Filter QFTInfra.Foundation QFTInfra.Foundation.Minkowski
open QFTInfra.WightmanAxiom (JointField JointDistribution JointSpectralSupport)
open scoped Topology InnerProductSpace

open QFTInfra.Foundation.Tube
open RealTime.Candidate (act act_differentiable)
open OPE.Buffered.Tube (point point_differentiableOn)

variable {H Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : JointField 2 H Λ} {W : JointDistribution 2 Λ} {n : ℕ} {l : Fin n → Λ}
    {v : Circle}

def move (v : Circle) (z : ℂ) (Z : ComplexConfig 2 n) : ComplexConfig 2 n :=
  act (path v z) Z

theorem move_continuous (v : Circle) :
    Continuous (Function.uncurry (move (n := n) v)) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  change Continuous (fun p : ℂ × ComplexConfig 2 n => ∑ a, path v p.1 j a * p.2 i a)
  exact continuous_finsetSum _ fun a _ =>
    ((path_diff v j a).continuous.comp continuous_fst).mul
      ((continuous_apply a).comp ((continuous_apply i).comp continuous_snd))

theorem move_diff (v : Circle) (Z : ComplexConfig 2 n) :
    Differentiable ℂ (fun z => move v z Z) := by
  intro z
  refine differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr fun j => ?_
  change DifferentiableAt ℂ (fun w => ∑ a, path v w j a * Z i a) z
  exact DifferentiableAt.fun_sum fun a _ => (path_diff v j a z).mul_const _

theorem move_spatial (v : Circle) (z : ℂ) : Differentiable ℂ (move (n := n) v z) :=
  act_differentiable _

theorem move_zero (v : Circle) (Z : ComplexConfig 2 n) : move v 0 Z = Z := by
  funext k
  simp [move, act, path_zero]

/-- The uncorrected real-time components continued to complex rapidity. -/
def shifted (W : JointDistribution 2 Λ) (s : Fin n → Channel Λ) (v : Circle)
    (z : ℂ) (Z : ComplexConfig 2 n) : ℂ :=
  evaluate s z (fun k => point (W n k) (move v z Z))

theorem Action.real {U : ℝ → H ≃ₗᵢ[ℂ] H} {s : Fin n → Channel Λ}
    (ha : Action J v U l s) (hr : J.Represents W) (hs : JointSpectralSupport W)
    (hp : ∀ t, J.Preserves (U t)) (Z : ComplexConfig 2 n) (hZ : Z ∈ forwardTube 2 n) :
    ∀ᶠ t : ℝ in 𝓝 0, point (W n l) Z = shifted W s v t Z := by
  filter_upwards [ha] with t ht
  unfold shifted move
  rw [path_real]
  exact tube_covariant hr hs (hp t) (L_proper v t) ht hZ

theorem shifted_spatial (W : JointDistribution 2 Λ) (s : Fin n → Channel Λ)
    (v : Circle) (z : ℂ) :
    DifferentiableOn ℂ (shifted W s v z) (move v z ⁻¹' forwardTube 2 n) := by
  intro Z hZ
  apply DifferentiableAt.differentiableWithinAt
  unfold shifted evaluate
  refine DifferentiableAt.fun_sum fun a _ => DifferentiableAt.const_mul ?_ _
  exact ((point_differentiableOn (W n (fun i => (s i).k (a i)))).differentiableAt
    ((UniqueCFT.Tube.isOpen_tube n).mem_nhds hZ)).comp Z (move_spatial v z Z)

theorem shifted_analytic (W : JointDistribution 2 Λ) (s : Fin n → Channel Λ) (v : Circle) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, ∀ Z : ComplexConfig 2 n, ‖z‖ < r →
      move v z Z ∈ forwardTube 2 n → AnalyticAt ℂ (fun w => shifted W s v w Z) z := by
  obtain ⟨r, hr, hd⟩ := analytic_radius s
  refine ⟨r, hr, ?_⟩
  intro z Z hz hZ
  let U := {w : ℂ | ‖w‖ < r} ∩ (fun w => move v w Z) ⁻¹' forwardTube 2 n
  have hu : U ∈ 𝓝 z := inter_mem
    ((isOpen_lt continuous_norm continuous_const).mem_nhds hz)
    ((move_diff v Z z).continuousAt.preimage_mem_nhds ((UniqueCFT.Tube.isOpen_tube n).mem_nhds hZ))
  refine DifferentiableOn.analyticAt ?_ hu
  intro w hw
  apply DifferentiableAt.differentiableWithinAt
  unfold shifted evaluate
  refine DifferentiableAt.fun_sum fun a _ => DifferentiableAt.mul ?_ ?_
  · exact (HasDerivAt.fun_finsetProd (u := Finset.univ)
      (fun i _ => (hd w hw.1 i (a i)).differentiableAt.hasDerivAt)).differentiableAt
  have hd' := ((point_differentiableOn (W n (fun i => (s i).k (a i)))).differentiableAt
    ((UniqueCFT.Tube.isOpen_tube n).mem_nhds hw.2)).comp w (move_diff v Z w)
  exact hd'

end StressTensor.IsingIII.Tilt
end
