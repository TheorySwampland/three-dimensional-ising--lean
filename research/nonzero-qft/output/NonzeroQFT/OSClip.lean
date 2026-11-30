module

public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.ContinuumField
import Mathlib.Topology.MetricSpace.Lipschitz

/-! Clipping smeared field evaluations to a bounded interval. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory ConstructiveQFT.OsterwalderSchraderAxiom

/-- Symmetric clipping at level B. -/
def cutoffClip (B x : ℝ) : ℝ := max (-B) (min B x)

theorem abs_cutoffClip_le {B : ℝ} (hB : 0 ≤ B) (x : ℝ) : |cutoffClip B x| ≤ B :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem abs_cutoffClip_sub_le (B x y : ℝ) : |cutoffClip B x - cutoffClip B y| ≤ |x - y| := by
  simpa only [cutoffClip, Real.dist_eq, NNReal.coe_one, one_mul, id_eq] using
    (((LipschitzWith.id.const_min B).const_max (-B)).dist_le_mul x y)

theorem cutoffClip_eq_self {B x : ℝ} (h : |x| ≤ B) : cutoffClip B x = x := by
  rw [cutoffClip, min_eq_right (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]

theorem abs_cutoffClip_le_abs {B : ℝ} (hB : 0 ≤ B) (x : ℝ) : |cutoffClip B x| ≤ |x| := by
  have h := abs_cutoffClip_sub_le B x 0
  simpa only [cutoffClip_eq_self (by simpa using hB : |(0 : ℝ)| ≤ B), sub_zero] using h

/-- The scalar-clipped field product is bounded and continuous on the strong dual. -/
def clippedFieldProduct {n : ℕ} (B : ℝ) (f : Fin n → RealTest) (ω : TemperedField) : ℝ :=
  ∏ i, cutoffClip B (ω (f i))

theorem continuous_clippedFieldProduct {n : ℕ} (B : ℝ) (f : Fin n → RealTest) :
    Continuous (clippedFieldProduct B f) :=
  continuous_finsetProd _ fun i _ =>
    continuous_const.max (continuous_const.min (continuous_eval_const (f i)))

theorem abs_clippedFieldProduct_le {n : ℕ} {B : ℝ} (hB : 0 ≤ B) (f : Fin n → RealTest)
    (ω : TemperedField) : |clippedFieldProduct B f ω| ≤ B ^ n := by
  rw [clippedFieldProduct, Finset.abs_prod, ← Fin.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => abs_cutoffClip_le hB _)

/-- The covariance of the two clipped products, with the second block spatially translated. -/
def clippedMomentCovariance (μ : FieldLaw) {n m : ℕ} (B : ℝ) (f : Fin n → RealTest)
    (g : Fin m → RealTest) (v : Point 2) : ℝ :=
  let gv := fun i => (g i).compSubConstCLM ℝ v
  (∫ ω, clippedFieldProduct B f ω * clippedFieldProduct B gv ω ∂μ.toMeasure) -
    (∫ ω, clippedFieldProduct B f ω ∂μ.toMeasure) * ∫ ω, clippedFieldProduct B gv ω ∂μ.toMeasure

/-- Large spatial translations decorrelate products of individually clipped evaluations
on the fine-mesh field laws. -/
def ClippedProbeProductClustering (ν : ProbabilityMeasure SpinConfiguration)
    (p : NormalizationProbe) (a : ℕ → ℝ) : Prop :=
  ∀ (n m : ℕ) (f : Fin n → RealTest) (g : Fin m → RealTest),
    (∀ i, HasCompactSupport (f i : Point 2 → ℝ)) → (∀ j, HasCompactSupport (g j : Point 2 → ℝ)) →
    ∀ B : ℝ, 1 ≤ B → ∀ ε : ℝ, 0 < ε →
    ∃ R > (0 : ℝ), ∀ v : Point 2, v 0 = 0 → R ^ 2 < ∑ i : Fin 2, v i.succ ^ 2 →
      ∀ᶠ j in atTop, |clippedMomentCovariance (probeFieldLaw ν p (a j)) B f g v| ≤ ε

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
