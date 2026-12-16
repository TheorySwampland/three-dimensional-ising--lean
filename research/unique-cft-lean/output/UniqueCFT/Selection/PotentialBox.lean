module

public import UniqueCFT.Selection.PotentialMixture
public import UniqueCFT.Selection.PotentialPrimitiveIntegral
public import UniqueCFT.Selection.PotentialMoment
public import UniqueCFT.Selection.Loop.Shift
import Mathlib.Tactic.Ring

/-! Joint time and angular integration at a fixed pair of radius labels.
Polynomial bounds are used only for the endpoint and the paid work. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open MeasureTheory Set Real Filter

abbrev boxLaw : Measure (ℝ × ℝ) := angleVolume.prod volume

def boxWeight (α p : ℝ) (z : ℝ × ℝ) := workDensity p z.1 * timeKernel α z.2

theorem boxWeight.measurable (α p : ℝ) : Measurable (boxWeight α p) :=
  ((workDensity.measurable _).comp measurable_fst).mul ((measurable_kernel _).comp measurable_snd)

theorem boxLaw.angle : ∀ᵐ z ∂boxLaw, z.1 ∈ Ioc (0:ℝ) 1 :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)

variable {α p t ε α' a b C : ℝ} {f : ℝ × ℝ → ℝ}

theorem boxWeight.nonneg (hα : 0 < α) (hp : 0 < p) (hp' : p < 1)
    {z : ℝ × ℝ} (hz : z.1 ∈ Ioc (0:ℝ) 1) : 0 ≤ boxWeight α p z :=
  mul_nonneg (workDensity.dominates hp hp' hz.1.le).1 (timeKernel_nonneg hα _)

theorem boxWeight.polynomial (hα : 0 < α) (hp : 0 < p) (hm : Measurable f)
    (hb : ∀ z, z.1 ∈ Ioc 0 1 → |f z| ≤ C * (1+|z.2|)^2) :
    Integrable (fun z => boxWeight α p z * f z) boxLaw := by
  have hi : Integrable (workDensity p) angleVolume := workDensity.finite hp
  apply (hi.abs.mul_prod ((weightedKernel_integrable hα 2).const_mul C)).mono'
    ((boxWeight.measurable _ _).mul hm).aestronglyMeasurable
  filter_upwards [boxLaw.angle] with z hz
  simp only [Real.norm_eq_abs,Pi.mul_apply,boxWeight,abs_mul,abs_of_nonneg (timeKernel_nonneg hα _)]
  exact (mul_le_mul_of_nonneg_left (hb z hz)
    (mul_nonneg (abs_nonneg _) (timeKernel_nonneg hα _))).trans_eq (by unfold weightedKernel; ring)

theorem boxWeight.integrable_joint (hα : 0 < α) (hp : 0 < p)
    {g : ℝ → ℝ} (hg : Weighted α g t) (hm : Measurable g) (hn : ∀ u, 0 ≤ g u)
    (a b : ℝ) :
    Integrable (Function.uncurry (fun z x => boxWeight α p z * g (t+z.2+x)))
      (boxLaw.prod (volume.restrict (Ioc a b))) := by
  have hi : Integrable (workDensity p) angleVolume := workDensity.finite hp
  have hj := hg.local_joint hα hm hn (neg_le.mp (le_max_left (-a) b)) (le_max_right (-a) b)
  have hq := measurePreserving_prodAssoc angleVolume (volume : Measure ℝ) (volume.restrict (Ioc a b))
  have hu := hq.integrable_comp_of_integrable (hi.mul_prod hj)
  simp only [boxWeight,mul_assoc]
  exact hu

end UniqueCFT.Selection.Loop
end
