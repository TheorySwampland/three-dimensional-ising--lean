module

public import StressTensor.Detect.Partition
public import StressTensor.KernelScale.Face
import UniqueCFT.Field.Ordered.Tilt
import UniqueCFT.Entropy.Kosaki.ComplexVector

/-! Local power measurements detect nonzero real vectors. Moving the
test to another Euclidean frame transports the measurement by the unitary
on fields. This lets us order the windows in any chosen direction. -/

@[expose] public section
noncomputable section
namespace StressTensor.Detect

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Coupling UniqueCFT.OrderedTest UniqueCFT.Entropy.Kosaki
open StressTensor.KernelScale

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {U V : Set (Point 2)} {n : ℕ}

theorem exists_power (hμ : IsSubsequentialScalingLimit ν p a μ)
    {y : Lp ℝ 2 μ.toMeasure} (hy : y ∈ space μ U) (hn : y ≠ 0) :
    ∃ (g : RealTest) (n : ℕ), HasCompactSupport ⇑g ∧ tsupport ⇑g ⊆ U ∧
      (∫ ω, y ω * ω g ^ n ∂μ.toMeasure) ≠ 0 := by
  by_contra he
  have h (f : Cylinder.Test U) (n : ℕ) : (∫ ω, y ω * ω f.val ^ n ∂μ.toMeasure) = 0 :=
    by_contra fun hh => he ⟨f.val, n, f.property.1, f.property.2, hh⟩
  have hi := (Lp.memLp y).integrable (by norm_num)
  apply hn
  apply Lp.ext
  exact (Lp.ae_eq_zero_of_forall_setIntegral_eq_zero' ℝ (localField_le U) y
    (by norm_num) (by norm_num) (fun _ _ _ => hi.integrableOn)
    (fun _ hs _ => integral_zero_of_power_pairings hμ (Lp.memLp y)
      (Lp.stronglyMeasurable y).measurable h hs)
    (mem_lpMeas_iff_aestronglyMeasurable.mp hy)).trans (Lp.coeFn_zero ℝ 2 μ.toMeasure).symm

private def moved (hμ : IsSubsequentialScalingLimit ν p a μ) (r : Rigid)
    (y : Lp ℝ 2 μ.toMeasure) : Lp ℂ 2 μ.toMeasure →L[ℂ] ℂ :=
  (innerSL ℂ (complexVector y)).comp
    (Lp.compMeasurePreservingₗᵢ ℂ r.sample (r.preserving hμ)).toContinuousLinearMap

private theorem moved_apply (hμ : IsSubsequentialScalingLimit ν p a μ)
    (r : Rigid) (y : Lp ℝ 2 μ.toMeasure) (f : Fin n → RealTest) :
    moved hμ r y (monomial hμ f) =
      ((∫ ω, y ω * ∏ i, ω (r.pull (f i)) ∂μ.toMeasure : ℝ) : ℂ) := by
  change inner ℂ (complexVector y)
    (Lp.compMeasurePreservingₗᵢ ℂ r.sample (r.preserving hμ) (monomial hμ f)) = _
  rw [L2.inner_def, ← integral_complex_ofReal]
  apply integral_congr_ae
  have hm : Lp.compMeasurePreservingₗᵢ ℂ r.sample (r.preserving hμ) (monomial hμ f)
      =ᵐ[μ.toMeasure] fun ω => (∏ i, ω (r.pull (f i)) : ℝ) :=
    (Lp.coeFn_compMeasurePreserving _ (r.preserving hμ)).trans
      ((r.preserving hμ).quasiMeasurePreserving.ae_eq_comp (monomial_ae hμ f))
  filter_upwards [Complex.ofRealCLM.coeFn_compLp y, hm] with ω hy hf
  simp only [complexVector, hy, hf, RCLike.inner_apply, Complex.ofRealCLM_apply,
    Complex.conj_ofReal, Complex.ofReal_mul]
  exact mul_comm _ _

theorem exists_sortable_pull (hμ : IsSubsequentialScalingLimit ν p a μ) (r : Rigid)
    {g : RealTest} (hg : HasCompactSupport ⇑g) (hv : tsupport ⇑(r.push g) ⊆ V)
    (hV : IsOpen V) (hpos : ∀ x ∈ V, 0 < x 0) {y : Lp ℝ 2 μ.toMeasure}
    (hn : (∫ ω, y ω * ω g ^ n ∂μ.toMeasure) ≠ 0) :
    ∃ f : Fin n → RealTest, Sortable f ∧ (∀ i, Window V (f i)) ∧
      (∫ ω, y ω * ∏ i, ω (r.pull (f i)) ∂μ.toMeasure) ≠ 0 := by
  have hcg : HasCompactSupport ⇑(r.push g) := by
    rw [show ⇑(r.push g) = ⇑g ∘ r.motion.symm from funext (r.push_apply g)]
    exact hg.comp_homeomorph _
  have hn' : moved hμ r y (monomial hμ (fun _ : Fin n => r.push g)) ≠ 0 := by
    rw [moved_apply]
    simpa only [Rigid.pull_push, Fin.prod_const, Complex.ofReal_ne_zero] using hn
  obtain ⟨f, hs, hw, he⟩ := exists_sortable hμ hcg hv hV hpos n (moved hμ r y) hn'
  rw [moved_apply] at he
  exact ⟨f, hs, hw, Complex.ofReal_ne_zero.mp he⟩

end StressTensor.Detect
end
