module

public import UniqueCFT.Entropy.Kosaki.ComplexVector
import Mathlib.Tactic.Ring

/-! Complexification of an insertion between two reflected observables.
No bound on the middle variable beyond square integrability is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Interior.Bilateral

open MeasureTheory Entropy.Kosaki
open scoped InnerProductSpace ComplexConjugate

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {θ : Ω → Ω}

def pair (θ : Ω → Ω) (F w G : Lp ℂ 2 μ) : ℂ :=
  ∫ ω, conj (F ω) * w ω * G (θ ω) ∂μ

def bounded {𝕜 : Type*} [NormedAddCommGroup 𝕜] (F : Lp 𝕜 2 μ) : Prop :=
  ∃ C : ℝ, ∀ᵐ ω ∂μ, ‖F ω‖ ≤ C

theorem bounded.real {F : Lp ℂ 2 μ} (h : bounded F) : bounded (Entropy.Kosaki.realPart F) := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,?_⟩
  filter_upwards [hC,Complex.reCLM.coeFn_compLp F] with ω hω hF
  rw [Entropy.Kosaki.realPart,hF,Complex.reCLM_apply,Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans hω

theorem bounded.imag {F : Lp ℂ 2 μ} (h : bounded F) : bounded (imagPart F) := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,?_⟩
  filter_upwards [hC,Complex.imCLM.coeFn_compLp F] with ω hω hF
  rw [imagPart,hF,Complex.imCLM_apply,Real.norm_eq_abs]
  exact (Complex.abs_im_le_norm _).trans hω

theorem bounded.complex {F : Lp ℝ 2 μ} (h : bounded F) : bounded (complexVector F) := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,?_⟩
  filter_upwards [hC,Complex.ofRealCLM.coeFn_compLp F] with ω hω hF
  rwa [complexVector,hF,Complex.ofRealCLM_apply,Complex.norm_real]

theorem bounded.abs {F : Lp ℝ 2 μ} (h : bounded F) :
    ∃ C : ℝ, ∀ᵐ ω ∂μ, |F ω| ≤ C := by
  simpa only [bounded, Real.norm_eq_abs] using h

theorem integrable_pair (hθ : MeasurePreserving θ μ μ) (F w : Lp ℂ 2 μ)
    {G : Lp ℂ 2 μ} (hG : bounded G) :
    Integrable (fun ω => conj (F ω) * w ω * G (θ ω)) μ := by
  have hf : MemLp (fun ω => conj (F ω)) 2 μ :=
    (Lp.memLp F).norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable F)) (Filter.Eventually.of_forall fun _ => (Complex.norm_conj _).le)
  obtain ⟨C,hC⟩ := hG
  exact (hf.integrable_mul (Lp.memLp w)).mul_bdd
    ((Lp.aestronglyMeasurable G).comp_quasiMeasurePreserving hθ.quasiMeasurePreserving)
    (hθ.quasiMeasurePreserving.ae hC)

theorem real_pair (hθ : MeasurePreserving θ μ μ) (F w G : Lp ℝ 2 μ) :
    pair θ (complexVector F) (complexVector w) (complexVector G) =
      (↑(∫ ω, F ω * w ω * G (θ ω) ∂μ) : ℂ) := by
  rw [pair,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [Complex.ofRealCLM.coeFn_compLp F,Complex.ofRealCLM.coeFn_compLp w,
    hθ.quasiMeasurePreserving.ae_eq_comp (Complex.ofRealCLM.coeFn_compLp G)] with ω a b c
  simp only [Function.comp_apply] at c
  simp only [complexVector,a,b,c,Complex.ofRealCLM_apply,Complex.conj_ofReal,Complex.ofReal_mul]

theorem pair_middle (hθ : MeasurePreserving θ μ μ) (F w v : Lp ℂ 2 μ)
    {G : Lp ℂ 2 μ} (hG : bounded G) :
    pair θ F (w + Complex.I • v) G = pair θ F w G + Complex.I * pair θ F v G := by
  rw [pair,pair,pair,← integral_const_mul,← integral_add (integrable_pair hθ F w hG)
    ((integrable_pair hθ F v hG).const_mul _)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add w (Complex.I • v),Lp.coeFn_smul Complex.I v] with ω a b
  rw [a,Pi.add_apply,b,Pi.smul_apply,smul_eq_mul]
  ring

theorem pair_left (hθ : MeasurePreserving θ μ μ) (F w : Lp ℂ 2 μ)
    {G : Lp ℂ 2 μ} (hG : bounded G) :
    pair θ F w G = pair θ (complexVector (Entropy.Kosaki.realPart F)) w G +
      conj Complex.I * pair θ (complexVector (imagPart F)) w G := by
  rw [pair,pair,pair,← integral_const_mul,← integral_add (integrable_pair hθ _ w hG)
    ((integrable_pair hθ _ w hG).const_mul _)]
  apply integral_congr_ae
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (Entropy.Kosaki.realPart F),
    Complex.ofRealCLM.coeFn_compLp (imagPart F), Complex.reCLM.coeFn_compLp F,
    Complex.imCLM.coeFn_compLp F] with ω a b c d
  have h : F ω = complexVector (Entropy.Kosaki.realPart F) ω + Complex.I * complexVector (imagPart F) ω := by
    rw [complexVector,complexVector,a,b,Complex.ofRealCLM_apply,Complex.ofRealCLM_apply,
      Entropy.Kosaki.realPart,imagPart,c,d,Complex.reCLM_apply,Complex.imCLM_apply,mul_comm,Complex.re_add_im]
  conv_lhs => rw [h,map_add,map_mul]
  ring

theorem pair_right (hθ : MeasurePreserving θ μ μ) (F w : Lp ℂ 2 μ)
    {G : Lp ℂ 2 μ} (hG : bounded G) :
    pair θ F w G = pair θ F w (complexVector (Entropy.Kosaki.realPart G)) +
      Complex.I * pair θ F w (complexVector (imagPart G)) := by
  rw [pair,pair,pair,← integral_const_mul,← integral_add (integrable_pair hθ F w hG.real.complex)
    ((integrable_pair hθ F w hG.imag.complex).const_mul _)]
  have he : ∀ᵐ ω ∂μ, G ω = complexVector (Entropy.Kosaki.realPart G) ω +
      Complex.I * complexVector (imagPart G) ω := by
    filter_upwards [Lp.coeFn_add (complexVector (Entropy.Kosaki.realPart G)) (Complex.I • complexVector (imagPart G)),
      Lp.coeFn_smul Complex.I (complexVector (imagPart G))] with ω a b
    rw [complexVector_parts,Pi.add_apply,b,Pi.smul_apply,smul_eq_mul] at a
    exact a
  apply integral_congr_ae
  filter_upwards [hθ.quasiMeasurePreserving.ae he] with ω h
  rw [h]
  ring

end UniqueCFT.StripWindow.Interior.Bilateral
end
