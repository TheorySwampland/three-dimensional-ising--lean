module

public import StressTensor.Joint.Probe.Product
public import UniqueCFT.Entropy.Kosaki.GermComplex
import Mathlib.Tactic.Ring

/-! Multiplication on the full Euclidean complex L². An exterior
pair of vectors can be arbitrary in L². Bounded test functions enter
only in the proof by density of the conditional replacement identity. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Coupling UniqueCFT.Radial UniqueCFT.Entropy.Kosaki
open Joint.Probe
open scoped InnerProductSpace ComplexConjugate

abbrev Bulk (μ : FieldLaw) := Lp ℂ 2 μ.toMeasure

abbrev record (μ : FieldLaw) (U : Set (Point 2)) :=
  lpMeas ℂ ℂ (localField U) 2 μ.toMeasure

variable {μ : FieldLaw} {f g : Ambient μ} {U V : Set (Point 2)}
    {x y : Bulk μ}

theorem record_mono (h : U ⊆ V) : record μ U ≤ record μ V :=
  complex_lpMeas_le (localSpace_mono μ h)

theorem mul_mem (hf : Joint.Capped (μ := μ) f) (x : Bulk μ) :
    MemLp (fun ω => (f ω : ℂ) * x ω) 2 μ.toMeasure := by
  obtain ⟨B, hB⟩ := hf
  refine (Lp.memLp x).of_le_mul (c := B)
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)).mul
      (Lp.aestronglyMeasurable x)) ?_
  filter_upwards [hB] with ω hω
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hω (norm_nonneg _)

def mulVec (hf : Joint.Capped (μ := μ) f) (x : Bulk μ) : Bulk μ :=
  (mul_mem hf x).toLp _

theorem mulVec_ae (hf : Joint.Capped (μ := μ) f) (x : Bulk μ) :
    mulVec hf x =ᵐ[μ.toMeasure] fun ω => (f ω : ℂ) * x ω :=
  (mul_mem hf x).coeFn_toLp

theorem mulVec_norm (hf : Joint.Capped (μ := μ) f) {B : ℝ}
    (hb : ∀ᵐ ω ∂μ.toMeasure, |f ω| ≤ B) (x : Bulk μ) : ‖mulVec hf x‖ ≤ B * ‖x‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hb, mulVec_ae hf x] with ω hω he
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hω (norm_nonneg _)

def multiplier (hf : Joint.Capped (μ := μ) f) : Bulk μ →L[ℂ] Bulk μ :=
  LinearMap.mkContinuous {
    toFun := mulVec hf
    map_add' := by
      intro x y
      apply Lp.ext
      filter_upwards [mulVec_ae hf (x+y), mulVec_ae hf x, mulVec_ae hf y,
        Lp.coeFn_add x y, Lp.coeFn_add (mulVec hf x) (mulVec hf y)] with ω h h₁ h₂ h₃ h₄
      rw [h, h₄, Pi.add_apply, h₁, h₂, h₃, Pi.add_apply, mul_add]
    map_smul' := by
      intro c x
      apply Lp.ext
      filter_upwards [mulVec_ae hf (c • x), mulVec_ae hf x, Lp.coeFn_smul c x,
        Lp.coeFn_smul c (mulVec hf x)] with ω h h₁ h₂ h₃
      simp only [RingHom.id_apply, h, h₃, Pi.smul_apply, h₁, h₂, smul_eq_mul, mul_left_comm]
  } hf.choose (mulVec_norm hf hf.choose_spec)

theorem multiplier_ae (hf : Joint.Capped (μ := μ) f) (x : Bulk μ) :
    multiplier hf x =ᵐ[μ.toMeasure] fun ω => (f ω : ℂ) * x ω :=
  mulVec_ae hf x

theorem multiplier_norm (hf : Joint.Capped (μ := μ) f) {B : ℝ}
    (hb : ∀ᵐ ω ∂μ.toMeasure, |f ω| ≤ B) (x : Bulk μ) :
    ‖multiplier hf x‖ ≤ B * ‖x‖ := mulVec_norm hf hb x

theorem multiplier_local (hf : Joint.Capped (μ := μ) f)
    (hl : f ∈ localSpace μ U) (hx : x ∈ record μ U) :
    multiplier hf x ∈ record μ U := by
  have h₁ := mem_lpMeas_iff_aestronglyMeasurable.mp hl
  have h₂ := mem_lpMeas_iff_aestronglyMeasurable.mp hx
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr
    (((Complex.continuous_ofReal.comp_aestronglyMeasurable h₁).mul h₂).congr
      (multiplier_ae hf x).symm)

theorem multiplier_inner (hf : Joint.Capped (μ := μ) f) (x y : Bulk μ) :
    ⟪x, multiplier hf y⟫_ℂ = ∫ ω, conj (x ω) * (f ω : ℂ) * y ω ∂μ.toMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [multiplier_ae hf y] with ω he
  rw [he, RCLike.inner_apply]
  ring

theorem multiplier_symmetric (hf : Joint.Capped (μ := μ) f) (x y : Bulk μ) :
    ⟪multiplier hf x, y⟫_ℂ = ⟪x, multiplier hf y⟫_ℂ := by
  rw [L2.inner_def, multiplier_inner]
  apply integral_congr_ae
  filter_upwards [multiplier_ae hf x] with ω he
  rw [he, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

theorem multiplier_real (hf : Joint.Capped (μ := μ) f) (u : Ambient μ) :
    multiplier hf (complexVector u) = complexVector (packet (μ := μ) f u) := by
  apply Lp.ext
  filter_upwards [multiplier_ae hf (complexVector u), packet_ae hf u,
    Complex.ofRealCLM.coeFn_compLp u, Complex.ofRealCLM.coeFn_compLp (packet (μ := μ) f u)]
    with ω h₁ h₂ h₃ h₄
  simp only [h₁, complexVector, h₃, h₄, Complex.ofRealCLM_apply, h₂, Complex.ofReal_mul]

theorem multiplier_exchange (hf : Joint.Capped (μ := μ) f) (hg : Joint.Capped (μ := μ) g)
    (he : ∀ u ∈ localSpace μ U, ⟪f, u⟫_ℝ = ⟪g, u⟫_ℝ)
    (hx : x ∈ record μ U) (hy : y ∈ record μ U) :
    ⟪x, multiplier hf y⟫_ℂ = ⟪x, multiplier hg y⟫_ℂ := by
  have hh (u v : Ambient μ) (hu : u ∈ localSpace μ U) (hv : v ∈ localSpace μ U) :
      ⟪complexVector u, multiplier hf (complexVector v)⟫_ℂ =
        ⟪complexVector u, multiplier hg (complexVector v)⟫_ℂ := by
    rw [multiplier_real, multiplier_real, complexVector_inner, complexVector_inner]
    apply congrArg Complex.ofReal
    refine test_bounded (μ := μ) ?_ hu
    intro Z hZ hb
    have hp {F : Ambient μ} (hF : Joint.Capped (μ := μ) F) :
        ⟪Z, packet (μ := μ) F v⟫_ℝ = ⟪F, packet (μ := μ) Z v⟫_ℝ := by
      rw [L2.inner_def, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [packet_ae hF v, packet_ae hb v] with ω h₁ h₂
      rw [h₁, h₂, Real.inner_apply, Real.inner_apply]
      ring
    rw [hp hf, hp hg, he _ (packet_local hb hZ hv)]
  rw [← complexVector_parts x, ← complexVector_parts y]
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    hh _ _ (realPart_mem hx) (realPart_mem hy), hh _ _ (realPart_mem hx) (imagPart_mem hy),
    hh _ _ (imagPart_mem hx) (realPart_mem hy), hh _ _ (imagPart_mem hx) (imagPart_mem hy)]

end StressTensor.IsingIII.RealTime
end
