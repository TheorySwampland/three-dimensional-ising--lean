module

public import StressTensor.IsingIII.Deformation.Variation.Basic
public import StressTensor.IsingIII.Deformation.Variation.Path.Composition
import StressTensor.IsingIII.Deformation.Variation.Path.Integral
import StressTensor.IsingIII.Deformation.Variation.Path.Implicit
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Topology.ContinuousMap.Algebra

/-! The time and initial point of a trajectory are treated as joint
parameters of a path equation on the fixed unit interval. -/

@[expose] public section
namespace StressTensor.IsingIII.Deformation.Variation.Path

open Filter Set QFTInfra.Foundation
open scoped Topology ContDiff NNReal

private theorem path_lipschitz (V : Point 2 → Point 2) (hv : ContDiff ℝ ∞ V)
    (hc : HasCompactSupport V) :
    ∃ K : ℝ≥0, LipschitzWith K (fun γ : C(Icc (0 : ℝ) 1, Point 2) =>
      (⟨V,hv.continuous⟩ : C(Point 2,Point 2)).comp γ) := by
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hv (by simp)
  refine ⟨K, LipschitzWith.of_dist_le_mul fun γ η => ?_⟩
  refine (ContinuousMap.dist_le (mul_nonneg K.coe_nonneg dist_nonneg)).mpr fun t => ?_
  exact (hK.dist_le_mul (γ t) (η t)).trans
    (mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist t) K.coe_nonneg)

private theorem endpoint {Φ : ℝ → Point 2 → Point 2}
    {g : ℝ × Point 2 → C(Icc (0 : ℝ) 1, Point 2)}
    (he : ∀ t : ℝ, |t| < 1 → ∀ x u, g (t,x) u = Φ (t * u.val) x)
    {z : ℝ × Point 2} (hz : |z.1| < 1) (hg : ContDiffAt ℝ ∞ g z) :
    ContDiffAt ℝ ∞ (fun y : ℝ × Point 2 => Φ y.1 y.2) z := by
  let u : Icc (0 : ℝ) 1 := ⟨1,right_mem_Icc.mpr zero_le_one⟩
  have h := ((ContinuousMap.evalCLM ℝ (M := Point 2) u).contDiff
    (n := ∞)).contDiffAt.comp z hg
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(continuous_fst.abs.tendsto z).eventually_lt_const hz] with w hw
  change Φ w.1 w.2 = g w u
  simpa only [u, mul_one] using (he w.1 hw w.2 u).symm

/-- All rescaled trajectories on the unit interval depend smoothly on
the time and starting point, on a common open time interval. -/
theorem rescaled_regular (V : Point 2 → Point 2) (hv : ContDiff ℝ ∞ V)
    (hc : HasCompactSupport V) (Φ : ℝ → Point 2 → Point 2) (h0 : ∀ x, Φ 0 x = x)
    (hd : ∀ t : ℝ, |t| < 1 → ∀ x, HasDerivAt (fun s => Φ s x) (V (Φ t x)) t) :
    ∃ (g : ℝ × Point 2 → C(Icc (0 : ℝ) 1, Point 2)) (r : ℝ),
      0 < r ∧ r ≤ 1 ∧ (∀ t : ℝ, |t| < 1 → ∀ x u, g (t,x) u = Φ (t * u.val) x) ∧
      ∀ z : ℝ × Point 2, |z.1| < r → ContDiffAt ℝ ∞ g z := by
  let A := fun γ : C(Icc (0 : ℝ) 1, Point 2) =>
    integral ((⟨V,hv.continuous⟩ : C(Point 2,Point 2)).comp γ)
  have hA : ContDiff ℝ ∞ A := integral.contDiff.comp (smooth_comp hv hc)
  obtain ⟨_,hK⟩ := path_lipschitz V hv hc
  have hpath (z : ℝ × Point 2) :
      ∃ γ : C(Icc (0 : ℝ) 1, Point 2), |z.1| < 1 →
        (∀ u, γ u = Φ (z.1 * u.val) z.2) ∧
        γ = ContinuousMap.const _ z.2 + z.1 • A γ := by
    by_cases ht : |z.1| < 1
    · obtain ⟨γ,hg,hγ⟩ := rescale_eq hv.continuous (α := fun s => Φ s z.2) ht
        (fun s hs => hd s hs z.2)
      rw [h0] at hγ
      exact ⟨γ,fun _ => ⟨hg,hγ⟩⟩
    · exact ⟨0,fun h => (ht h).elim⟩
  choose g hg using hpath
  obtain ⟨r,hr,hr',hs⟩ := smooth_solution A hA (integral.lipschitzWith.comp hK)
    (ContinuousLinearMap.const ℝ _) g (fun t ht x => (hg (t,x) ht).2)
  exact ⟨g,r,hr,hr',fun t ht x => (hg (t,x) ht).1,hs⟩

/-- For a smooth compactly supported velocity, the selected trajectories
are jointly smooth for small times independently of their initial point. -/
theorem regular (V : Point 2 → Point 2) (hv : ContDiff ℝ ∞ V)
    (hc : HasCompactSupport V) (Φ : ℝ → Point 2 → Point 2) (h0 : ∀ x, Φ 0 x = x)
    (hd : ∀ t : ℝ, |t| < 1 → ∀ x, HasDerivAt (fun s => Φ s x) (V (Φ t x)) t) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ z : ℝ × Point 2, |z.1| < r →
      ContDiffAt ℝ ∞ (fun y : ℝ × Point 2 => Φ y.1 y.2) z := by
  obtain ⟨g,r,hr,hr',he,hg⟩ := rescaled_regular V hv hc Φ h0 hd
  exact ⟨r,hr,hr',fun z hz => endpoint he (hz.trans_le hr') (hg z hz)⟩

end StressTensor.IsingIII.Deformation.Variation.Path
end
