module

public import StressTensor.IsingIII.RealTime.Glue.Boundary
import NonzeroQFT.RegularityPropagation
import Mathlib.Tactic.Positivity

/-! The weighted Cauchy integral is holomorphic in each variable and
jointly continuous. On a smaller disk the denominator is separated
from zero uniformly on the integration circle. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Glue

open Set Metric Filter MeasureTheory Complex
open scoped Topology ComplexConjugate
open ConstructiveQFT.Model.Ising3D.ScalingLimit (differentiableOn_integral_of_bounded_holomorphic)

variable {r C : ℝ} {F : ℂ → ℂ → ℂ} {z k : ℂ}

def kernel (r : ℝ) (F : ℂ → ℂ → ℂ) (z k : ℂ) (θ : ℝ) : ℂ :=
  deriv (circleMap 0 r) θ •
    ((circleMap 0 r θ - z)⁻¹ • weighted r F k (circleMap 0 r θ))

def raw (r : ℝ) (F : ℂ → ℂ → ℂ) (z k : ℂ) : ℂ :=
  ∮ w in C(0, r), (w-z)⁻¹ • weighted r F k w

theorem raw_eq (r : ℝ) (F : ℂ → ℂ → ℂ) (z k : ℂ) :
    raw r F z k = ∫ θ in Icc (0 : ℝ) (2 * Real.pi), kernel r F z k θ :=
  circleIntegral_def_Icc _ _ _

theorem open_parameter (r : ℝ) : IsOpen {k : ℂ | r < k.re} :=
  isOpen_lt continuous_const continuous_re

theorem circle_ne (hz : ‖z‖ < r) (θ : ℝ) : circleMap 0 r θ - z ≠ 0 := by
  apply sub_ne_zero.mpr
  intro he
  have h := congrArg norm he
  rw [norm_circleMap_zero, abs_of_pos ((norm_nonneg z).trans_lt hz)] at h
  exact hz.ne' h

namespace Boundary

variable (b : Boundary F r C)
include b

theorem continuous_kernel (hz : ‖z‖ < r) (hk : r < k.re) :
    Continuous (kernel r F z k) := by
  have hc := (b.continuous_weighted hk).comp_continuous
    (continuous_circleMap 0 r) (circleMap_mem_sphere 0 b.pos.le)
  have hd : Continuous (deriv (circleMap 0 r)) := by
    rw [funext (deriv_circleMap _ _)]
    exact (continuous_circleMap _ _).mul continuous_const
  have hi := ((continuous_circleMap 0 r).sub continuous_const).inv₀ (circle_ne hz)
  exact hd.smul (hi.smul hc)

theorem kernel_parameter (z : ℂ) (θ : ℝ) :
    DifferentiableOn ℂ (fun k => kernel r F z k θ) {k | r < k.re} := by
  have he : ‖circleMap 0 r θ‖ = r := (norm_circleMap_zero r θ).trans (abs_of_pos b.pos)
  exact ((b.holomorphic_weighted he).const_smul (circleMap 0 r θ - z)⁻¹).const_smul
    (deriv (circleMap 0 r) θ)

theorem kernel_joint_at {q : ℂ × ℂ} (hz : ‖q.1‖ < r) (hk : r < q.2.re) (θ : ℝ) :
    ContinuousAt (fun p : ℂ × ℂ => kernel r F p.1 p.2 θ) q := by
  have he : ‖circleMap 0 r θ‖ = r := (norm_circleMap_zero r θ).trans (abs_of_pos b.pos)
  have hc := ((b.holomorphic_weighted he).differentiableAt
    ((open_parameter r).mem_nhds (show q.2 ∈ {k : ℂ | r < k.re} from hk))).continuousAt
  have hi : ContinuousAt (fun p : ℂ × ℂ => (circleMap 0 r θ - p.1)⁻¹) q :=
    (continuousAt_const.sub continuousAt_fst).inv₀ (circle_ne hz θ)
  have hd : ContinuousAt (fun _ : ℂ × ℂ => deriv (circleMap 0 r) θ) q := continuousAt_const
  exact hd.smul (hi.smul (hc.comp continuousAt_snd))

theorem kernel_bound {a : ℝ} (hz : ‖z‖ ≤ a) (ha : a < r) (hk : r < k.re) (θ : ℝ) :
    ‖kernel r F z k θ‖ ≤ r * ((r-a)⁻¹ * ((2*r)^4 * |C| * r)) := by
  have he : ‖circleMap 0 r θ‖ = r := (norm_circleMap_zero r θ).trans (abs_of_pos b.pos)
  have hd : r-a ≤ ‖circleMap 0 r θ - z‖ := by
    refine le_trans ?_ (norm_sub_norm_le _ _)
    rw [he]
    exact sub_le_sub_left hz _
  have hr := b.pos
  rw [kernel, norm_smul, norm_smul, deriv_circleMap, norm_mul, he, norm_I, mul_one, norm_inv]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (inv_anti₀ (sub_pos.mpr ha) hd)
    (b.uniform_bound he hk) (norm_nonneg _) (inv_nonneg.mpr (sub_nonneg.mpr ha.le))) hr.le

theorem raw_second (hz : ‖z‖ < r) :
    DifferentiableOn ℂ (raw r F z) {k | r < k.re} := by
  rw [show raw r F z = (fun k => ∫ θ in Icc (0 : ℝ) (2 * Real.pi), kernel r F z k θ)
    from funext (raw_eq r F z)]
  exact differentiableOn_integral_of_bounded_holomorphic
    (μ := volume.restrict (Icc (0 : ℝ) (2 * Real.pi))) (H := kernel r F z)
    (open_parameter r) (b.kernel_parameter z)
    (fun _ hk => (b.continuous_kernel hz hk).aestronglyMeasurable)
    (fun _ hk => b.kernel_bound le_rfl hz hk)

theorem raw_first (hk : r < k.re) :
    DifferentiableOn ℂ (fun z => raw r F z k) (ball 0 r) := by
  intro z hz
  have hn : z ∉ sphere (0 : ℂ) |r| := by
    rw [abs_of_pos b.pos, mem_sphere]
    exact (mem_ball.mp hz).ne
  have hd := hasDerivAt_circleIntegral_sub_inv_smul
    (ContinuousOn.circleIntegrable b.pos.le (b.continuous_weighted hk)) hn
  exact hd.differentiableAt.differentiableWithinAt

theorem raw_joint_at {q : ℂ × ℂ} (hz : ‖q.1‖ < r) (hk : r < q.2.re) :
    ContinuousAt (fun p : ℂ × ℂ => raw r F p.1 p.2) q := by
  obtain ⟨a, hza, har⟩ := exists_between hz
  have hn : ∀ᶠ p : ℂ × ℂ in 𝓝 q, ‖p.1‖ < a ∧ r < p.2.re :=
    ((continuous_fst.norm.tendsto q).eventually_lt_const hza).and
      (((continuous_re.comp continuous_snd).tendsto q).eventually_const_lt hk)
  simp_rw [raw_eq]
  apply continuousAt_of_dominated
    (μ := volume.restrict (Icc (0 : ℝ) (2 * Real.pi)))
    (F := fun p : ℂ × ℂ => kernel r F p.1 p.2)
    (bound := fun _ => r * ((r-a)⁻¹ * ((2*r)^4 * |C| * r)))
  · exact hn.mono fun _ h => (b.continuous_kernel (h.1.trans har) h.2).aestronglyMeasurable
  · exact hn.mono fun _ h => ae_of_all _ (b.kernel_bound h.1.le har h.2)
  · exact integrable_const _
  · exact ae_of_all _ (b.kernel_joint_at hz hk)

end Boundary
end StressTensor.IsingIII.RealTime.Glue
end
