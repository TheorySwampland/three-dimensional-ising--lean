module

public import UniqueCFT.Conformal.Radial.EvenWindow
public import UniqueCFT.Conformal.Radial.ParityMotion
import Mathlib.Tactic.Ring

/-! Approximation in the completed field law retaining the desired
parities as pointwise identities of the finite cylinders. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial.Gap

open Coupling Coupling.Reserve MeasureTheory Filter
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (hμ : IsSubsequentialScalingLimit ν p a μ) {U : Set (Point 2)} {s : ℝ}
    {x y : Ambient μ} {F G : TemperedField → ℝ} {c : ℝ}

def blendLp (c : ℝ) (x y : Ambient μ) : Ambient μ := (1/2:ℝ) • (x + c • y)

theorem blend_ae (c : ℝ) (hx : x =ᵐ[μ.toMeasure] F) (hy : y =ᵐ[μ.toMeasure] G) :
    blendLp c x y =ᵐ[μ.toMeasure] blend c F G := by
  refine (Lp.coeFn_smul _ _).trans ?_
  filter_upwards [Lp.coeFn_add x (c • y),Lp.coeFn_smul c y,hx,hy] with ω h₁ h₂ h₃ h₄
  simp only [Pi.smul_apply,h₁,Pi.add_apply,h₂,h₃,h₄,smul_eq_mul,blend]

theorem blend_tendsto {f : ℕ → Ambient μ} (hf : Tendsto f atTop (𝓝 x))
    (T : Ambient μ →ₗᵢ[ℝ] Ambient μ) (he : T x = c • x) (hc : c*c = 1) :
    Tendsto (fun n => blendLp c (f n) (T (f n))) atTop (𝓝 x) := by
  have ht := (hf.add ((T.continuous.continuousAt.tendsto.comp hf).const_smul c)).const_smul
    (1/2:ℝ)
  rw [he,smul_smul,hc,one_smul,← two_smul ℝ,smul_smul,
    show (1/2:ℝ)*2 = 1 by ring,one_smul] at ht
  exact ht

theorem approx (hx : x ∈ localSpace μ U) : ∃ f : ℕ → Ambient μ, Tendsto f atTop (𝓝 x) ∧
    ∀ n, ∃ F, Window U F ∧ f n =ᵐ[μ.toMeasure] F := by
  have h : x ∈ closure (Cylinder.functions U μ.toMeasure : Set (Ambient μ)) :=
    Cylinder.total _ _ hx
  obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp h
  refine ⟨f,ht,fun n => ?_⟩
  obtain ⟨ι,hi,g,A,C,hA,hC,he⟩ := hf n
  exact ⟨_,⟨ι,hi,g,A,C,hA,hC,rfl⟩,he⟩

theorem approx_even (hx : x ∈ localSpace μ U) (he : spinLp hμ x = x) :
    ∃ f : ℕ → Ambient μ, Tendsto f atTop (𝓝 x) ∧
      ∀ n, ∃ F, Window U F ∧ FieldEven F ∧ f n =ᵐ[μ.toMeasure] F := by
  obtain ⟨f,ht,hf⟩ := approx hx
  refine ⟨_,blend_tendsto (c := 1) ht (spinLp hμ) (by rw [he,one_smul]) (one_mul _),
    fun n => ?_⟩
  obtain ⟨F,hF,hx⟩ := hf n
  exact ⟨evenPart F,evenPart_window hF,evenPart_even F,blend_ae _ hx
    ((spinLp_ae hμ (f n)).trans ((neg_preserving hμ).quasiMeasurePreserving.ae_eq_comp hx))⟩

theorem oddPart_even (he : FieldEven F) : FieldEven (oddPart F) := by
  intro ω
  simp only [oddPart,blend,Function.comp_apply,he _,central_neg]

theorem approx_odd (hx : x ∈ localSpace μ (inside s)) (he : spinLp hμ x = x)
    (ho : invertLp hμ x = -x) :
    ∃ f : ℕ → Ambient μ, Tendsto f atTop (𝓝 x) ∧
      ∀ n, ∃ F, Window (inside s) F ∧ FieldEven F ∧ FieldOdd F ∧ f n =ᵐ[μ.toMeasure] F := by
  obtain ⟨f,ht,hf⟩ := approx_even hμ hx he
  refine ⟨_,blend_tendsto (c := -1) ht (invertLp hμ) (by rw [ho,neg_one_smul]) (by ring),
    fun n => ?_⟩
  obtain ⟨F,hF,hG,hx⟩ := hf n
  exact ⟨oddPart F,oddPart_window hF,oddPart_even hG,oddPart_odd F,blend_ae _ hx
    ((invertLp_ae hμ (f n)).trans ((central.preserving hμ).quasiMeasurePreserving.ae_eq_comp hx))⟩

end UniqueCFT.Radial.Gap
end
