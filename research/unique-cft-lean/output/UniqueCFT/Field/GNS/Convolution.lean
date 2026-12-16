module

public import UniqueCFT.Field.GNS.Test
public import UniqueCFT.Field.GNS.Derivative
import OSReconstruction.GeneralResults.SchwartzFubini
import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43FourierLaplaceClosure
import NonzeroQFT.EuclideanTranslationTest

/-! The spacetime smearing of a one-field vacuum vector is symmetric
in its two real tests. We exchange integration with an actual tempered
Wightman functional, tested against a dense family of polynomial vectors. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open QFTInfra.Foundation QFTInfra.WightmanAxiom MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (continuous_schwartz_shift)
open scoped InnerProductSpace

variable {d : ℕ}

private abbrev CTest (d : ℕ) := SchwartzMap (Point d) ℂ

private theorem shift_growth (g : CTest d) (k l : ℕ) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ x : Point d,
      SchwartzMap.seminorm ℝ k l (g.compSubConstCLM ℂ x) ≤ C * (1 + ‖x‖) ^ N := by
  obtain ⟨D, hD, h⟩ := SCV.seminorm_translateSchwartz_le k l g
  refine ⟨D+1, k, by positivity, fun x => ?_⟩
  have he : g.compSubConstCLM ℂ x = SCV.translateSchwartz (-x) g := by
    ext z
    rw [SchwartzMap.compSubConstCLM_apply, SCV.translateSchwartz_apply, sub_eq_add_neg]
  rw [he, ← schwartz_seminorm_complex_eq_real]
  exact (h (-x)).trans (by rw [norm_neg]; gcongr; linarith)

private theorem convolution_form (T : CTest d →L[ℂ] ℂ) (f g : CTest d) :
    ∃ Φ : CTest d, (∀ y, Φ y = ∫ x, g (y-x) * f x) ∧
      T Φ = ∫ x, T (g.compSubConstCLM ℂ x) * f x := by
  have hc : Continuous (fun x => g.compSubConstCLM ℂ x) := continuous_schwartz_shift g
  exact schwartz_clm_fubini_exchange T _ f hc (shift_growth g)

private theorem convolution_swap (T : CTest d →L[ℂ] ℂ) (f g : CTest d) :
    (∫ x, T (g.compSubConstCLM ℂ x) * f x) = ∫ x, T (f.compSubConstCLM ℂ x) * g x := by
  obtain ⟨Φ, hΦ, he⟩ := convolution_form T f g
  obtain ⟨Ψ, hΨ, he'⟩ := convolution_form T g f
  rw [← he, ← he']
  congr 1
  ext y
  rw [hΦ, hΨ, ← integral_sub_left_eq_self (fun x => f (y-x) * g x) volume y]
  simp only [sub_sub_cancel, mul_comm]

variable [NeZero d] (R : WightmanFamily d)

private def wordTest (u : List (Letter d)) : CTest d →L[ℂ] ℂ where
  toFun f := R.W (u.length + 1) ((tensor u).conjTensorProduct
    (f.prependField (tensor ([] : List (Letter d)))))
  map_add' f g := by
    rw [SchwartzMap.prependField_add_left, SchwartzMap.conjTensorProduct_add_right,
      (R.axioms.linear _).map_add]
  map_smul' c f := by
    rw [SchwartzMap.prependField_smul_left, SchwartzMap.conjTensorProduct_smul_right,
      (R.axioms.linear _).map_smul, RingHom.id_apply]
  cont := (R.axioms.tempered _).comp
    (OSReconstruction.conjTensorProduct_continuous_closure.comp
      (continuous_const.prodMk (SchwartzMap.prependField_continuous_left _)))

private theorem wordTest_shift (u : List (Letter d)) (f : Letter d) (x : Point d) :
    wordTest R u ((SchwartzMap.postcompCLM Complex.ofRealCLM f).compSubConstCLM ℂ x) =
      ⟪vector R u, translation R x (one R f)⟫_ℂ := by
  rw [one, translation_vector]
  exact (inner_cons R u [] (shift x f)).symm

theorem integrable_smear (f : Letter d) (ξ : space R) :
    Integrable (fun x => f x • translation R x ξ) := by
  refine (f.integrable.norm.mul_const ‖ξ‖).mono'
    ((f.continuous.smul (continuous_translation R ξ)).aestronglyMeasurable) ?_
  exact Filter.Eventually.of_forall fun x => by rw [norm_smul, norm_translation]

/-- Swapping the test and the window is an exact Hilbert-space
identity, with no assumption on the support or sign of either test. -/
theorem smear_swap (f g : Letter d) :
    (∫ x, f x • translation R x (one R g)) = ∫ x, g x • translation R x (one R f) := by
  apply (family R).eq_of_vector_inner
  intro u
  change ⟪vector R u, _⟫_ℂ = ⟪vector R u, _⟫_ℂ
  rw [← integral_inner (integrable_smear R f _) _, ← integral_inner (integrable_smear R g _) _]
  have hh := convolution_swap (wordTest R u) (SchwartzMap.postcompCLM Complex.ofRealCLM f)
    (SchwartzMap.postcompCLM Complex.ofRealCLM g)
  simp only [wordTest_shift, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply] at hh
  simpa only [inner_smul_right_eq_smul, Complex.real_smul, mul_comm] using hh

end UniqueCFT.GNS
end
