module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.MagneticPair.Definition
public import StressTensor.Primary.Span
import UniqueCFT.Analysis.HarmonicProfile
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FunProp

/-! Angular subtraction at a fixed pair separation. The only information
needed about the probability on directions is its support and second moment. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open MagneticPair
open scoped Matrix.Norms.Elementwise

variable {k m : ℕ} {x : Config 2 k} {y : Config 2 m} {p : Point 2}
    {r : ℝ} {ω : Measure (Point 2)}

private theorem integrable_unit {E : Type*} [NormedAddCommGroup E] [IsFiniteMeasure ω]
    {g : Point 2 → E} (hu : ∀ᵐ f ∂ω, radius f = 1)
    (hg : ContinuousOn g {f | radius f = 1}) : Integrable g ω := by
  have hr : Continuous (radius : Point 2 → ℝ) := by unfold radius; fun_prop
  have hc : IsCompact {f : Point 2 | radius f = 1} := by
    refine (isCompact_closedBall (0 : Point 2) 1).of_isClosed_subset
      (isClosed_eq hr continuous_const) ?_
    intro f hf
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (UniqueCFT.norm_le_euclidean_radius f).trans_eq hf
  have hi := hg.integrableOn_compact (μ := ω) hc
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (s := {f | radius f = 1}) hu] at hi

/-- Off-diagonal regularity gives integrability under every finite measure
carried by the unit sphere, including measures with atoms. -/
theorem integrable_normalizedPair {K : MixedKernel} [IsFiniteMeasure ω]
    (hs : IsSmoothOffDiagonal K)
    (hsep : ∀ f : Point 2, radius f = 1 →
      IsSeparated x (Fin.cons (p + (r / 2) • f) (Fin.cons (p - (r / 2) • f) y)))
    (hu : ∀ᵐ f ∂ω, radius f = 1) (Δ : ℝ) (A : Fin k → Tensor) :
    Integrable (fun f => normalizedPair Δ K x y A p f r) ω := by
  have hc : Continuous (fun f : Point 2 =>
      ((x, Fin.cons (p + (r / 2) • f) (Fin.cons (p - (r / 2) • f) y)) :
        Config 2 k × Config 2 (m + 2))) := by
    fun_prop
  apply integrable_unit hu
  exact continuousOn_const.mul ((hs k (m + 2) A).continuousOn.comp hc.continuousOn
    (fun f hf => hsep f hf))

/-- The isotropic second moment is killed by the trace condition in
the distinguished slot. No invariance of the measure is required. -/
theorem mean_shear {K : MixedKernel} [IsProbabilityMeasure ω]
    (hK : IsSymmetricTraceless K) (hs : IsSeparated (Fin.cons p x) y)
    (A : Fin k → Tensor) (e : Point 2)
    (hu : ∀ᵐ f ∂ω, radius f = 1)
    (hm : ∀ i j : Fin 3, (∫ f, f i * f j ∂ω) = if i = j then (1 : ℝ) / 3 else 0) :
    Integrable (fun f => Primary.head K x y A p (Primary.shear e f)) ω ∧
      (∫ f, Primary.head K x y A p (Primary.shear e f) ∂ω) =
        Primary.head K x y A p (Matrix.vecMulVec e e) := by
  have hi := integrable_unit (E := Tensor) (g := fun f => Matrix.vecMulVec f f) hu
    (continuous_id.matrix_vecMulVec continuous_id).continuousOn
  have hd : (∫ f, Matrix.vecMulVec f f ∂ω) = ((1 : ℝ) / 3) • (1 : Tensor) := by
    ext i j
    have hh := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.integral_comp_comm hi
    change (∫ f, f i * f j ∂ω) = (∫ f, Matrix.vecMulVec f f ∂ω) i j at hh
    rw [← hh, hm, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    split <;> simp
  let L : Tensor →ₗ[ℝ] ℝ := {
    toFun := Primary.head K x y A p
    map_add' := Primary.head_add K x y A p
    map_smul' := Primary.head_smul K x y A p }
  have hI := (integrable_const (μ := ω) (Matrix.vecMulVec e e)).sub hi
  refine ⟨L.toContinuousLinearMap.integrable_comp hI, ?_⟩
  apply (L.toContinuousLinearMap.integral_comp_comm hI).trans
  change Primary.head K x y A p (∫ f, Matrix.vecMulVec e e - Matrix.vecMulVec f f ∂ω) = _
  rw [integral_sub (integrable_const _) hi, hd, Primary.head_sub, Primary.head_smul,
    Primary.head_one hK hs]
  simp

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {ℓ : ℝ × ℝ} {T : StressInsertion} {C Δ c ε : ℝ} {A : Fin k → Tensor} {e : Point 2}

/-- Integrating a uniform bound on the pair difference costs no
measure-dependent constant. The same separation works for every law. -/
theorem angular_of_pair (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (hs : IsSeparated (Fin.cons p x) y)
    (hsep : ∀ f : Point 2, radius f = 1 →
      IsSeparated x (Fin.cons (p + (r / 2) • f) (Fin.cons (p - (r / 2) • f) y)))
    (hε : 0 < ε)
    (hpair : ∀ f : Point 2, radius f = 1 →
      |(normalizedPair Δ T.kernel x y A p e r - normalizedPair Δ T.kernel x y A p f r) / r ^ 3 -
        c * Primary.head T.kernel x y A p (Primary.shear e f)| < ε / 2)
    (ω : Measure (Point 2)) (hω : IsProbabilityMeasure ω)
    (hu : ∀ᵐ f ∂ω, radius f = 1)
    (hm : ∀ i j : Fin 3, (∫ f, f i * f j ∂ω) = if i = j then (1 : ℝ) / 3 else 0) :
    Integrable (fun f => normalizedPair Δ T.kernel x y A p f r) ω ∧
      |(normalizedPair Δ T.kernel x y A p e r -
          (∫ f, normalizedPair Δ T.kernel x y A p f r ∂ω)) / r ^ 3 -
        c * T.kernel (k + 1) m (Fin.cons p x) y
          (Fin.cons (Matrix.vecMulVec e e) A)| < ε := by
  have hp := integrable_normalizedPair hT.smooth hsep hu Δ A
  obtain ⟨hi,he⟩ := mean_shear hT.symmetricTraceless hs A e hu hm
  refine ⟨hp, ?_⟩
  have hb : ∀ᵐ f ∂ω,
      ‖(normalizedPair Δ T.kernel x y A p e r - normalizedPair Δ T.kernel x y A p f r) / r ^ 3 -
        c * Primary.head T.kernel x y A p (Primary.shear e f)‖ ≤ ε / 2 := by
    filter_upwards [hu] with f hf
    rw [Real.norm_eq_abs]
    exact (hpair f hf).le
  have h := norm_integral_le_of_norm_le_const hb
  have hq := ((integrable_const (normalizedPair Δ T.kernel x y A p e r)).sub hp).div_const (r ^ 3)
  simp only [Pi.sub_apply] at hq
  rw [integral_sub hq (hi.const_mul c), integral_div, integral_sub (integrable_const _) hp,
    integral_const_mul, he] at h
  apply lt_of_le_of_lt _ (half_lt_self hε)
  simpa [Primary.head, Real.norm_eq_abs] using h

end StressTensor.IsingIII.OPE
end
