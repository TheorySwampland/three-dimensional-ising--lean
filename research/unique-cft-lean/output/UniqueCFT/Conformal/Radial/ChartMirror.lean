module

public import UniqueCFT.Conformal.Radial.Identify
public import UniqueCFT.Conformal.Radial.ReflectTest
public import UniqueCFT.Conformal.Radial.Records

/-! A single measure-preserving change of variables carries the
time reflection to spherical inversion on the ambient real L² space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial.Chart

open MeasureTheory Filter Coupling GNS.Spectrum.Wick
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} {φ : TemperedField ≃ᵐ TemperedField}
    (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hm : MeasurePreserving φ μ.toMeasure μ.toMeasure)
    (h : Kelvin.Reads μ Δ φ)

include hμ h

theorem reads {f : RealTest} (hf : Away f) :
    ∀ᵐ ω ∂μ.toMeasure, sample φ ω f = ω (chartTest Δ f hf) := by
  filter_upwards [(first.preserving hμ).quasiMeasurePreserving.ae (h _ hf.moved)] with ω he
  exact he

include hm

theorem mirror :
    φ ∘ sample φ =ᵐ[μ.toMeasure] sample φ ∘ timeMirror.sample := by
  have hp := preserving hμ hm
  refine eq_of_plane_free hμ (hm.comp hp) (hp.comp (timeMirror.preserving hμ)) ?_
  intro f hf hs
  have ha : Away f := ⟨hf,hs⟩
  filter_upwards [hp.quasiMeasurePreserving.ae (h _ ha.good),
    reads hμ h (ha.inverted Δ),
    (timeMirror.preserving hμ).quasiMeasurePreserving.ae (reads hμ h ha)] with ω hx hy hz
  rw [Function.comp_apply,Function.comp_apply,hx,hy,hz,Rigid.sample_apply,chartTest_reflect]

theorem mirror_lp (x : Ambient μ) :
    pull hμ hm (Lp.compMeasurePreserving φ hm x) = reflectLp hμ (pull hμ hm x) := by
  let hp := preserving hμ hm
  let ht := timeMirror.preserving hμ
  apply Lp.ext
  refine ((Lp.coeFn_compMeasurePreserving _ hp).trans
    (hp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving x hm))).trans ?_
  refine EventuallyEq.trans ?_ ((Lp.coeFn_compMeasurePreserving _ ht).trans
    (ht.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving x hp))).symm
  exact (mirror hμ hm h).mono fun _ he => congrArg x he

end UniqueCFT.Radial.Chart
end
