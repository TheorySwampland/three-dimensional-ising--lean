module

public import UniqueCFT.Conformal.Radial.Strong
public import UniqueCFT.Conformal.Radial.Identify
public import UniqueCFT.Conformal.Kelvin.Window
import Mathlib.Tactic.Ring

/-! Unit inversion reverses the dilation parameter. This identity first
holds on individual compactly supported measurements. It then holds
almost everywhere on fields and exactly on the ambient real L² space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open MeasureTheory Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Diamond (scaleTest scaleTest_apply)
open Real (exp exp_pos)
open scoped RealInnerProductSpace

theorem good_scale (Δ t : ℝ) {f : RealTest} (hf : Kelvin.Good f) :
    Kelvin.Good (scaleTest Δ t f) := by
  have h := (GNS.Spectrum.Edge.supported_scaleTest Δ t (tsupport ⇑f) f).mp
    ⟨hf.1,Set.Subset.rfl⟩
  refine ⟨h.1,fun hz => ?_⟩
  obtain ⟨x,hx,he⟩ := h.2 hz
  exact hf.nonzero hx ((smul_eq_zero.mp he).resolve_left (exp_pos _).ne')

theorem inv_scale (t : ℝ) (x : Point 2) :
    Kelvin.inv (exp (-t) • x) = exp t • Kelvin.inv x := by
  rw [Kelvin.inv,Kelvin.inv,radius_scale (exp_pos _),mul_pow,mul_inv,smul_smul,
    smul_smul,Real.exp_neg,inv_pow,inv_inv,mul_right_comm]
  congr 2
  rw [sq,mul_assoc,mul_inv_cancel₀ (exp_pos _).ne',mul_one]

theorem test_reverse (Δ t : ℝ) (f : RealTest) (hf : Kelvin.Good f) :
    Kelvin.test Δ (scaleTest Δ (-t) f) (good_scale Δ (-t) hf) =
      scaleTest Δ t (Kelvin.test Δ f hf) := by
  ext x
  rw [Kelvin.test_apply,scaleTest_apply,scaleTest_apply,Kelvin.test_apply,neg_neg,
    inv_scale,radius_scale (exp_pos _),Real.mul_rpow (exp_pos _).le (show 0 ≤ radius x from Real.sqrt_nonneg _),
    ← Real.exp_mul]
  have he : exp (t * (Δ-3)) * exp (-t * (2*Δ-6)) = exp (-t * (Δ-3)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← he]
  ring

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} {φ : TemperedField → TemperedField}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)
    (hp : MeasurePreserving φ μ.toMeasure μ.toMeasure) (h : Kelvin.Reads μ Δ φ)

include hμ hs hp h in
theorem sample_reverse (t : ℝ) :
    sample Δ t ∘ φ =ᵐ[μ.toMeasure] φ ∘ sample Δ (-t) := by
  refine eq_of_good hμ ((sample_preserving hs t).comp hp)
    (hp.comp (sample_preserving hs (-t))) ?_
  intro f hf
  filter_upwards [h _ (good_scale Δ (-t) hf),
    (sample_preserving hs (-t)).quasiMeasurePreserving.ae (h f hf)] with ω ha hb
  rw [Function.comp_apply,Function.comp_apply,sample_apply,ha,hb,sample_apply,
    neg_neg,test_reverse]

include hμ h in
theorem move_reverse (t : ℝ) (x : Ambient μ) :
    Lp.compMeasurePreserving φ hp (move hs t x) =
      move hs (-t) (Lp.compMeasurePreserving φ hp x) := by
  apply Lp.ext
  refine ((Lp.coeFn_compMeasurePreserving _ hp).trans
    (hp.quasiMeasurePreserving.ae_eq_comp (move_ae hs t x))).trans ?_
  refine EventuallyEq.trans ?_ ((move_ae hs (-t) _).trans
    ((sample_preserving hs (-t)).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving x hp))).symm
  exact (sample_reverse hμ hs hp h t).mono fun _ hx => congrArg x hx

end UniqueCFT.Radial
end
