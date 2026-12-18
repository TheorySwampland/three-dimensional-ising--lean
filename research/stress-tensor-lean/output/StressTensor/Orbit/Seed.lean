module

public import StressTensor.Orbit.Basic
public import UniqueCFT.Lattice.Even.Readout
import StressTensor.Charge.Window.Bump
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! A radial unit-mass profile. Spatial scale and center are made
explicit so the same family can be used after any coordinate reflection. -/

@[expose] public section
noncomputable section
namespace StressTensor.Orbit

open MeasureTheory Filter QFTInfra.Foundation UniqueCFT.Sampling
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.Separation
open scoped Topology

structure Seed where
  test : RealTest
  compact : HasCompactSupport ⇑test
  nonneg : ∀ x, 0 ≤ test x
  mass : (∫ x, test x) = 1
  support : ∀ x, test x ≠ 0 → ‖x‖ ≤ 1
  radial : ∀ {x y : Point 2}, radius x = radius y → test x = test y

open scoped ContDiff in
theorem seed_exists : Nonempty Seed := by
  let b : ContDiffBump (0 : ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
  let f : Point 2 → ℝ := fun x => b (radius x ^ 2)
  have hs : ContDiff ℝ ∞ f := b.contDiff.comp Charge.Window.radius_square_smooth
  have hp (x : Point 2) : 0 ≤ f x := b.nonneg
  have hbound (x : Point 2) (hx : f x ≠ 0) : ‖x‖ ≤ 1 := by
    have hx' : radius x ^ 2 < 1 := by
      by_contra! hr
      exact hx (b.zero_of_le_dist (by rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]; exact hr))
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    have hi := (Charge.Window.coord_square x i).trans_lt hx'
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  have hc : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hbound x hx
  have hzero : f 0 = 1 := b.one_of_mem_closedBall (by simp [radius,b])
  have hi := hs.continuous.integrable_of_hasCompactSupport hc (μ := volume)
  have hm : 0 < ∫ x, f x := by
    rw [integral_pos_iff_support_of_nonneg hp hi]
    exact volume.measure_pos_of_mem_nhds
      (hs.continuous.continuousAt.eventually_ne (x := 0) (hzero.trans_ne one_ne_zero))
  let c := (∫ x, f x)⁻¹
  have hcc : HasCompactSupport (fun x => c * f x) := hc.smul_left (f := fun _ => c)
  refine ⟨⟨hcc.toSchwartzMap (contDiff_const.mul hs), hcc,
    fun x => mul_nonneg (inv_pos.mpr hm).le (hp x), ?_, ?_, ?_⟩⟩
  · change (∫ x, c * f x) = 1
    rw [integral_const_mul, inv_mul_cancel₀ hm.ne']
  · exact fun x hx => hbound x (fun he => hx (show c * f x = 0 by rw [he, mul_zero]))
  intro x y h
  change c * f x = c * f y
  rw [show f x = f y by simp [f,h]]

variable (r : Seed) (t : ℝ) (ht : 0 < t)

def bump (x : Point 2) : RealTest :=
  let hc : HasCompactSupport (fun y => t⁻¹ ^ 3 * r.test (t⁻¹ • (y-x))) :=
    ((r.compact.comp_smul (inv_ne_zero ht.ne')).comp_homeomorph
      (Homeomorph.subRight x)).smul_left (f := fun _ => t⁻¹ ^ 3)
  hc.toSchwartzMap (contDiff_const.mul ((r.test.smooth _).comp (by fun_prop)))

theorem bump_apply (x y : Point 2) : bump r t ht x y = t⁻¹ ^ 3 * r.test (t⁻¹ • (y-x)) := rfl

theorem bump_support (x y : Point 2) (h : bump r t ht x y ≠ 0) : ‖y-x‖ ≤ t := by
  have h' := r.support (t⁻¹ • (y-x)) (fun he => h (by rw [bump_apply, he, mul_zero]))
  rwa [norm_smul, Real.norm_of_nonneg (inv_pos.mpr ht).le, inv_mul_le_iff₀ ht, mul_one] at h'

theorem bump_compact (x : Point 2) : HasCompactSupport ⇑(bump r t ht x) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x t) ?_
  intro y hy
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact bump_support _ _ _ _ _ hy

def smooth (g h : Fin 4) (R : ℝ) (f : Point 2 → ℝ) (ω : TemperedField) : ℝ :=
  ∫ x, f x * (ω (bump r t ht (act g x)) * ω (bump r t ht (act h x))) ∂localVolume R

def smoothSum (d : Fin 4) (R : ℝ) (f : Point 2 → ℝ) (ω : TemperedField) : ℝ :=
  ∑ g : Fin 4, smooth r t ht g (op g d) R f ω

theorem smooth_eq_integral (g h : Fin 4) (R : ℝ) (f : Point 2 → ℝ)
    (hf : ∀ x, f x ≠ 0 → ‖x‖ ≤ R) (ω : TemperedField) :
    smooth r t ht g h R f ω =
      ∫ x, f x * (ω (bump r t ht (act g x)) * ω (bump r t ht (act h x))) := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  exact mul_eq_zero_of_left (by
    by_contra h
    exact hx (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hf x h))) _

end StressTensor.Orbit
end
