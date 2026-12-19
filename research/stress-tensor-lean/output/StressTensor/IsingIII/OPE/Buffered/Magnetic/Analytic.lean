module

public import StressTensor.IsingIII.OPE.Buffered.Magnetic.Basic
public import UniqueCFT.Field.Analytic
import UniqueCFT.Field.ReflectionBump
import UniqueCFT.Conformal.Tube.Ordered
import Mathlib.Analysis.Analytic.Constructions

/-! The ordered chamber is open and convex. Reflection of the first
configuration separates the two words, so the ordinary magnetic kernel
is analytic on the entire product chamber in the original field units. -/

@[expose] public section
namespace StressTensor.IsingIII.OPE.Buffered.Magnetic

open Filter QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {n : ℕ}

theorem isOpen_ordered : IsOpen {X : Config 2 n | Ordered X} := by
  convert! UniqueCFT.Tube.ordered_open n using 1
  ext X
  exact ⟨fun h i => ⟨h.1 i, fun _ hij => h.2 hij⟩,
    fun h => ⟨fun i => (h i).1, fun i j => (h i).2 j⟩⟩

theorem convex_ordered : Convex ℝ {X : Config 2 n | Ordered X} := by
  intro X hX Y hY a b ha hb hab
  obtain rfl | ha' := ha.eq_or_lt
  · rw [zero_add] at hab
    rwa [zero_smul, zero_add, hab, one_smul]
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hX.1 i)) (mul_nonneg hb (hY.1 i).le)
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hX.2 hij) ha')
      (mul_le_mul_of_nonneg_left (hY.2 hij).le hb)

/-- Undo variance normalization on the separated locus. The probe
scale is a fixed positive constant at every insertion. -/
theorem analytic_kernel (h : IsMagneticCFTLimit ν z μ R Δ)
    {K : CorrelationKernel} (hK : RepresentsSeparatedMoments μ K) (n : ℕ) :
    AnalyticOnNhd ℝ (K n) {X | Function.Injective X} := by
  obtain ⟨p⟩ := (inferInstance : Nonempty NormalizationTest)
  obtain ⟨a, _, ha, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hμ := (Probe.full h p).isSubsequentialScalingLimit (a := a) ⟨ha, ht⟩
  have hA := separated_kernel_analytic (ν := ν) hμ (hK.rescale (Joint.probeScale μ p)⁻¹) n
  have hp := pow_ne_zero n (Probe.probeScale_pos h p).ne'
  intro X hX
  have hc : AnalyticAt ℝ (fun Y =>
      Joint.probeScale μ p ^ n * ((Joint.probeScale μ p)⁻¹ ^ n * K n Y)) X :=
    analyticAt_const.mul (hA X hX)
  simpa only [inv_pow, mul_inv_cancel_left₀ hp] using hc

private theorem analytic_reflected_append (p : Config 2 n × Config 2 n) :
    AnalyticAt ℝ (fun q : Config 2 n × Config 2 n =>
      Fin.append (fun i => QFTInfra.OsterwalderSchraderAxiom.timeReflection 2 (q.1 i)) q.2) p := by
  apply AnalyticAt.pi
  refine Fin.addCases (fun i => ?_) (fun j => ?_)
  · simp only [Fin.append_left, ← coordinate_mirror_eq_time_reflection]
    exact ((coordinateFieldMirror 0).reflect.toContinuousLinearMap.comp
      ((ContinuousLinearMap.proj i : Config 2 n →L[ℝ] Point 2).comp
        (ContinuousLinearMap.fst ℝ _ _))).analyticAt p
  · simp only [Fin.append_right]
    exact ((ContinuousLinearMap.proj j : Config 2 n →L[ℝ] Point 2).comp
      (ContinuousLinearMap.snd ℝ _ _)).analyticAt p

/-- Joint real analyticity of the complex Gram entry on the product
of ordered chambers, including the empty word. -/
theorem analytic_gram_kernel (h : IsMagneticCFTLimit ν z μ R Δ)
    {K : CorrelationKernel} (hK : RepresentsSeparatedMoments μ K) (n : ℕ) :
    AnalyticOnNhd ℝ (fun p : Config 2 n × Config 2 n =>
      (K (n + n) (Fin.append
        (fun i => QFTInfra.OsterwalderSchraderAxiom.timeReflection 2 (p.1 i)) p.2) : ℂ))
      ({X | Ordered X} ×ˢ {X | Ordered X}) := by
  rintro p ⟨hX, hY⟩
  have hi := reflected_append_injective hX.1 hY.1 hX.injective hY.injective
  apply (Complex.ofRealCLM.analyticAt _).comp
  exact (analytic_kernel h hK (n + n) _ hi).comp_of_eq (analytic_reflected_append p) rfl

#check @isOpen_ordered
#print axioms isOpen_ordered
#check @convex_ordered
#print axioms convex_ordered
#check @analytic_kernel
#print axioms analytic_kernel
#check @analytic_gram_kernel
#print axioms analytic_gram_kernel

end StressTensor.IsingIII.OPE.Buffered.Magnetic
