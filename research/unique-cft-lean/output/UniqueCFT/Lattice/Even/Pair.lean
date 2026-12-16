module

public import UniqueCFT.Lattice.Even.Bound
public import UniqueCFT.Lattice.Even.Integral

/-! Convergence of sampled cross covariances on bounded windows, with no
cutoff at the diagonal. The two grids can vary independently. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Sampling

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (spinCorrelation)
open scoped Topology

/-- The limiting two-point kernel written in displacement coordinates. -/
def limitPair (K : CorrelationKernel) (x y : Point 2) : ℝ := K 2 ![0, y - x]

theorem measurable_pair (ν : CriticalState) (p : NormalizationTest) {a : ℝ} (P Q : Grid a) :
    Measurable (fun z : Point 2 × Point 2 => pair ν p P Q z.1 z.2) :=
  ((measurable_of_countable (spinCorrelation ν)).comp
    ((Q.measurable.comp measurable_snd).sub (P.measurable.comp measurable_fst))).div_const _

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {R : ℝ}

theorem tendsto_site (hm : IsVanishingMesh mesh) (P : ∀ n, Grid (mesh n)) (x : Point 2) :
    Tendsto (fun n => latticePoint (mesh n) ((P n).site x)) atTop (𝓝 x) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (P n).close x) hm.2

theorem tendsto_pair (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hK : RepresentsSeparatedMoments μ K) (P Q : ∀ n, Grid (mesh n))
    {x y : Point 2} (hxy : x ≠ y) :
    Tendsto (fun n => pair ν p (P n) (Q n) x y) atTop (𝓝 (limitPair K x y)) := by
  refine tendsto_lattice_two_point (ν := ν) hμ hK (sub_ne_zero.mpr hxy.symm)
    (u := fun n => (Q n).site y - (P n).site x) ?_
  refine ((tendsto_site hμ.1 Q y).sub (tendsto_site hμ.1 P x)).congr'
    (Eventually.of_forall fun n => ?_)
  ext i
  simp only [latticePoint, Pi.sub_apply, Int.cast_sub, mul_sub]

private theorem diameter {x y : Point 2} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖y - x‖ ≤ 2 * R :=
  (norm_sub_le y x).trans (by linarith)

/-- Weighted integrals of the sampled two-point functions converge even
for bounded, varying, merely measurable test weights. -/
theorem tendsto_pair_integral (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hK : RepresentsSeparatedMoments μ K) (hR : 0 < R)
    (P Q : ∀ n, Grid (mesh n)) (w : ℕ → Point 2 × Point 2 → ℝ)
    (u : Point 2 × Point 2 → ℝ) (hm : ∀ n, Measurable (w n))
    {B : ℝ} (hb : ∀ n z, |w n z| ≤ B) (hw : ∀ z, Tendsto (fun n => w n z) atTop (𝓝 (u z))) :
    Tendsto (fun n => ∫ z, w n z * pair ν p (P n) (Q n) z.1 z.2
      ∂(localVolume R).prod (localVolume R)) atTop
      (𝓝 (∫ z, u z * limitPair K z.1 z.2 ∂(localVolume R).prod (localVolume R))) := by
  obtain ⟨β, C, _, hβ, _, hbound⟩ := pair_bound (ν := ν) hμ hK (show 0 < 2 * R by positivity)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z => B * C * ‖z.2 - z.1‖ ^ (-β)) ?_ ?_
      ((integrable_difference_rpow (by linarith : β < 3) R).const_mul _) ?_
  · exact Eventually.of_forall fun n =>
      ((hm n).mul (measurable_pair ν p (P n) (Q n))).aestronglyMeasurable
  · filter_upwards [hbound] with n hn
    filter_upwards [ae_pair R] with z hz
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pair_nonneg ν p _ _), mul_assoc]
    exact mul_le_mul (hb n z) (hn _ _ _ _ hz.1 (diameter hz.2.1 hz.2.2))
      (pair_nonneg ν p _ _) ((abs_nonneg _).trans (hb n z))
  · filter_upwards [ae_pair R] with z hz
    exact (hw z).mul (tendsto_pair (ν := ν) hμ hK P Q hz.1)

/-- Strong local L² convergence of the sampled cross covariance. The
strict margin below 3/2 is used when squaring the majorant. -/
theorem tendsto_pair_sq_error (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hK : RepresentsSeparatedMoments μ K) (hR : 0 < R) (P Q : ∀ n, Grid (mesh n)) :
    Tendsto (fun n => ∫ z, (pair ν p (P n) (Q n) z.1 z.2 - limitPair K z.1 z.2) ^ 2
      ∂(localVolume R).prod (localVolume R)) atTop (𝓝 0) := by
  let γ := (localVolume R).prod (localVolume R)
  let X (n : ℕ) (z : Point 2 × Point 2) := pair ν p (P n) (Q n) z.1 z.2
  let Y (z : Point 2 × Point 2) := limitPair K z.1 z.2
  have hm (n) : AEStronglyMeasurable (X n) γ :=
    (measurable_pair ν p (P n) (Q n)).aestronglyMeasurable
  have ht : ∀ᵐ z ∂γ, Tendsto (fun n => X n z) atTop (𝓝 (Y z)) :=
    (ae_pair R).mono fun _ hz => tendsto_pair (ν := ν) hμ hK P Q hz.1
  have hY := aestronglyMeasurable_of_tendsto_ae atTop hm ht
  obtain ⟨β, C, _, hβ, hC, hbound⟩ := pair_bound (ν := ν) hμ hK (show 0 < 2 * R by positivity)
  have hlim : Tendsto (fun n => ∫ z, (X n z - Y z) ^ 2 ∂γ) atTop
      (𝓝 (∫ _ : Point 2 × Point 2, (0 : ℝ) ∂γ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z => (2 * C) ^ 2 * ‖z.2 - z.1‖ ^ (-(2 * β))) ?_ ?_
      ((integrable_difference_rpow (by linarith : 2 * β < 3) R).const_mul _) ?_
    · exact Eventually.of_forall fun n => ((hm n).sub hY).pow 2
    · filter_upwards [hbound] with n hn
      filter_upwards [ae_pair R, ht] with z hz htz
      have hb : ∀ᶠ m in atTop, |X m z| ≤ C * ‖z.2 - z.1‖ ^ (-β) := by
        filter_upwards [hbound] with m hm'
        rw [abs_of_nonneg (show 0 ≤ X m z from pair_nonneg ν p _ _)]
        exact hm' _ _ _ _ hz.1 (diameter hz.2.1 hz.2.2)
      have hx : |X n z| ≤ C * ‖z.2 - z.1‖ ^ (-β) := by
        rw [abs_of_nonneg (show 0 ≤ X n z from pair_nonneg ν p _ _)]
        exact hn _ _ _ _ hz.1 (diameter hz.2.1 hz.2.2)
      have hy := le_of_tendsto htz.abs hb
      have hsq : ‖z.2 - z.1‖ ^ (-(2 * β)) = (‖z.2 - z.1‖ ^ (-β)) ^ 2 := by
        rw [← Real.rpow_mul_natCast (norm_nonneg _), Nat.cast_ofNat, show -β * 2 = -(2*β) by ring]
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hsq, ← mul_pow]
      apply sq_le_sq.mpr
      rw [abs_of_nonneg (by positivity : 0 ≤ 2 * C * ‖z.2 - z.1‖ ^ (-β))]
      exact (abs_sub _ _).trans (by linarith only [hx, hy])
    · filter_upwards [ht] with z hz
      simpa only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
        (hz.sub_const (Y z)).pow 2
  simpa only [integral_zero] using hlim

end UniqueCFT.Sampling
end
