module

public import NonzeroQFT.OSCutoff
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Factorization of the cutoff Schwinger distribution on real tensor tests. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom MeasureTheory

private theorem hasSum_tuple_product {ι : Type*} (n : ℕ)
    (g : Fin n → ι → ℝ) (b : Fin n → ℝ) (h : ∀ i, HasSum (g i) (b i)) :
    HasSum (fun z : Fin n → ι => ∏ i, g i (z i)) (∏ i, b i) := by
  classical
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have ht := ih (fun i => g i.succ) (fun i => b i.succ) (fun i => h i.succ)
    have hp := (h 0).mul ht
      (summable_mul_of_summable_norm (h 0).summable.norm ht.summable.norm)
    apply (Fin.consEquiv (fun _ : Fin (n + 1) => ι)).hasSum_iff.mp
    unfold Function.comp
    simpa only [Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ] using hp

/-- Averaging the joint lattice sum against a real external product gives the
mixed moment of the pushforward magnetization law at that mesh. -/
theorem cutoffJointMoment_eq_mixedMoment (ν : ProbabilityMeasure SpinConfiguration)
    (p : NormalizationProbe) {a : ℝ} (hm : IsMagnetizationAtMesh a) {n : ℕ}
    (f : Fin n → RealTest) (t : Test 2 n)
    (ht : ∀ x, t x = (∏ i, f i (x i) : ℝ)) :
    cutoffJointMoment ν p a n t = (mixedMoment (probeFieldLaw ν p a) f : ℂ) := by
  let c := (normalization ν p a)⁻¹
  let g (σ : SpinConfiguration) (i : Fin n) (z : Site) :=
    (c * (a ^ 3 * spinValue σ z)) * f i (latticePoint a z)
  have hs (σ : SpinConfiguration) (i : Fin n) :
      HasSum (g σ i) (normalizedMagnetization ν p a σ (f i)) := by
    have he := (hm.1 σ).mapL (ContinuousLinearMap.applyₗ ℝ (RingHom.id ℝ) (f i))
    change HasSum (fun z => (a ^ 3 * spinValue σ z) * f i (latticePoint a z))
      (rawMagnetization a σ (f i)) at he
    change HasSum _ (c * rawMagnetization a σ (f i))
    simpa only [g, mul_assoc] using he.mul_left c
  have heval (σ : SpinConfiguration) :
      (∑' z : Fin n → Site,
        ((∏ i, c * (a ^ 3 * spinValue σ (z i)) : ℝ) : ℂ) *
          t (fun i => latticePoint a (z i))) =
        ((∏ i, normalizedMagnetization ν p a σ (f i) : ℝ) : ℂ) := by
    have hprod := hasSum_tuple_product n (g σ) _ (hs σ)
    refine Eq.trans ?_ (hprod.mapL Complex.ofRealCLM).tsum_eq
    apply tsum_congr
    intro z
    rw [ht]
    simp only [Complex.ofRealCLM_apply, g, Finset.prod_mul_distrib, Complex.ofReal_mul]
  have hmeas : Measurable (normalizedMagnetization ν p a) :=
    (continuous_const_smul c).measurable.comp hm.2
  have hcont : Continuous (fun ω : TemperedField => ∏ i, ω (f i)) :=
    continuous_finsetProd _ fun i _ => continuous_eval_const (f i)
  unfold cutoffJointMoment mixedMoment probeFieldLaw
  rw [ProbabilityMeasure.toMeasure_map, integral_map hmeas.aemeasurable
    hcont.measurable.aestronglyMeasurable, ← integral_complex_ofReal]
  exact integral_congr_ae (Filter.Eventually.of_forall heval)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
