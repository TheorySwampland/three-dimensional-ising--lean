module

public import UniqueCFT.Conformal.Radial.FactorTest
public import UniqueCFT.Conformal.Radial.TwoPoles
public import UniqueCFT.Conformal.Radial.MirrorMotion
public import UniqueCFT.Conformal.Radial.Markov

/-! The translated inversion identity on the actual magnetic law.
Only the two-pole test identity and preservation of the law are
needed to pass to the ambient real Hilbert space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open Coupling MeasureTheory Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Real (log)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} {φ ψ : TemperedField → TemperedField}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)
    (hp : MeasurePreserving φ μ.toMeasure μ.toMeasure) (h : Kelvin.Reads μ Δ φ) {y : Point 2}

def pull (hp : MeasurePreserving φ μ.toMeasure μ.toMeasure) : Ambient μ →ₗᵢ[ℝ] Ambient μ :=
  Lp.compMeasurePreservingₗᵢ ℝ _ hp

theorem pull_ae (x : Ambient μ) : pull hp x =ᵐ[μ.toMeasure] x ∘ φ :=
  Lp.coeFn_compMeasurePreserving x hp

theorem pull_comp (hq : MeasurePreserving ψ μ.toMeasure μ.toMeasure) (x : Ambient μ) :
    pull hp (pull hq x) = pull (hq.comp hp) x := by
  apply Lp.ext
  exact (pull_ae hp _).trans
    ((hp.quasiMeasurePreserving.ae_eq_comp (pull_ae hq x)).trans (pull_ae _ _).symm)

theorem pull_congr (hq : MeasurePreserving ψ μ.toMeasure μ.toMeasure)
    (he : φ =ᵐ[μ.toMeasure] ψ) (x : Ambient μ) : pull hp x = pull hq x := by
  apply Lp.ext
  refine (pull_ae hp _).trans (EventuallyEq.trans ?_ (pull_ae hq x).symm)
  exact he.mono fun _ hω => congrArg x hω

include hμ hs hp h in
theorem factor_sample (hy : y ≠ 0) :
    shift y ∘ φ =ᵐ[μ.toMeasure] φ ∘ shift (Kelvin.inv y) ∘ φ ∘ (mirror y).sample ∘
      sample Δ (-log (sqLength y)⁻¹) ∘ shift (Kelvin.inv y) := by
  let b := Kelvin.inv y
  let g := (mirror y).sample ∘ sample Δ (-log (sqLength y)⁻¹) ∘ shift b
  have hg : MeasurePreserving g μ.toMeasure μ.toMeasure :=
    ((mirror y).preserving hμ).comp ((sample_preserving hs _).comp (shift_preserving hμ b))
  let k := shift b ∘ φ ∘ g
  have hk : MeasurePreserving k μ.toMeasure μ.toMeasure := (shift_preserving hμ b).comp (hp.comp hg)
  refine eq_of_two hμ ((shift_preserving hμ y).comp hp) (hp.comp hk) (y := -y) ?_
  intro f hf hz
  filter_upwards [h _ (Factor.shifted hf.1 hz),
    hk.quasiMeasurePreserving.ae (h f hf),
    hg.quasiMeasurePreserving.ae (h _ (Factor.twice Δ hf hz))] with ω hl hr hi
  change shift y (φ ω) f = φ (k ω) f
  rw [shift_apply,hl,hr]
  change ω _ = shift b (φ (g ω)) (Kelvin.test Δ f hf)
  rw [shift_apply,hi,Factor.test Δ hy hf hz]
  unfold g
  rw [Function.comp_apply,Function.comp_apply,Rigid.sample_apply,sample_apply,
    neg_neg,shift_apply]

include h in
theorem factor_action (hy : y ≠ 0) (x : Ambient μ) :
    pull hp (shiftLp hμ y x) =
      place hμ hs (Kelvin.inv y) (sqLength y)⁻¹
        (reflectLp hμ y (pull hp (shiftLp hμ (Kelvin.inv y) (pull hp x)))) := by
  rw [place_apply]
  let ha := shift_preserving hμ y
  let hb := shift_preserving hμ (Kelvin.inv y)
  let hm := (mirror y).preserving hμ
  let hd := sample_preserving hs (-log (sqLength y)⁻¹)
  change pull hp (pull ha x) =
    pull hb (pull hd (pull hm (pull hp (pull hb (pull hp x)))))
  simp only [pull_comp]
  exact pull_congr _ _ (factor_sample hμ hs hp h hy) x

end UniqueCFT.Radial
end
