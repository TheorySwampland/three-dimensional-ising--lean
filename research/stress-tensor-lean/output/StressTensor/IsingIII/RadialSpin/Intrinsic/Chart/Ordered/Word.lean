module

public import StressTensor.IsingIII.OPE.Buffered.Magnetic.Unit
public import UniqueCFT.Conformal.Radial.Space

/-! Reflection across the time-zero plane leaves the projected word
unchanged. Each magnetic letter retains both its mass and the change of
units between the original law and the variance-normalized law. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open Filter MeasureTheory UniqueCFT UniqueCFT.GNS.Spectrum UniqueCFT.Radial
open UniqueCFT.Entropy.Kosaki QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology InnerProductSpace

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {p : NormalizationTest} {a : ℕ → ℝ} {n : ℕ}
    (h : IsMagneticCFTLimit ν z η R Δ) (M : RealTime.Unit.Model η R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law η p))

include M in
theorem ordered_plane_reflect (F : Lp ℂ 2 (Probe.law η p).toMeasure) :
    (Wick.plane (Probe.law η p)).orthogonalProjectionOnto
        (Lp.compMeasurePreservingₗᵢ ℂ Wick.timeMirror.sample (Wick.timeMirror.preserving hμ) F) =
      (Wick.plane (Probe.law η p)).orthogonalProjectionOnto F := by
  apply ext_inner_right ℂ
  intro x
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  have hf := complex_reflection_fixed (Wick.timeMirror.preserving hμ)
    (fun _ hx => Wick.fixed_on_plane hμ (Wick.actualPair M.reconstruction)
      (Wick.partner_spec M.reconstruction) hx) x.property
  exact (congrArg (fun y => inner ℂ
    (Lp.compMeasurePreservingₗᵢ ℂ Wick.timeMirror.sample (Wick.timeMirror.preserving hμ) F) y)
    hf.symm).trans (LinearIsometry.inner_map_map _ F x.val)

theorem ordered_reflect_vector (u : OrderedTest n) (g : Fin n → RealTest)
    (hu : ∀ i, u.f i = Wick.timeMirror.pull (g i)) (c : Fin n → ℝ)
    {F : Ambient (Probe.law η p)} (hF : F =ᵐ[(Probe.law η p).toMeasure]
      fun ω => ∏ i, (Joint.probeScale η p * (c i * ω (g i)))) :
    Lp.compMeasurePreservingₗᵢ ℂ Wick.timeMirror.sample (Wick.timeMirror.preserving hμ)
        (complexVector F) =
      ((∏ i, c i : ℝ) : ℂ) • ((Joint.probeScale η p : ℂ) ^ n • u.vector hμ) := by
  let hd := Wick.timeMirror.preserving hμ
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving (complexVector F) hd).trans ?_
  filter_upwards [hd.quasiMeasurePreserving.ae (Complex.ofRealCLM.coeFn_compLp F),
    hd.quasiMeasurePreserving.ae hF, u.vector_ae hμ,
    Lp.coeFn_smul ((∏ i, c i : ℝ) : ℂ) ((Joint.probeScale η p : ℂ) ^ n • u.vector hμ),
    Lp.coeFn_smul ((Joint.probeScale η p : ℂ) ^ n) (u.vector hμ)]
    with ω hc hf hv h₁ h₂
  simp only [Function.comp_apply, complexVector, hc, Complex.ofRealCLM_apply, hf,
    h₁, h₂, hv, OrderedTest.eval, Pi.smul_apply, smul_eq_mul, hu,
    Coupling.Rigid.sample_apply, Finset.prod_mul_distrib, Fin.prod_const,
    Complex.ofReal_mul, Complex.ofReal_pow]
  exact mul_left_comm _ _ _

theorem ordered_plane_word (u : OrderedTest n) (g : Fin n → RealTest)
    (hu : ∀ i, u.f i = Wick.timeMirror.pull (g i)) (c : Fin n → ℝ)
    {F : Ambient (Probe.law η p)} (hF : F =ᵐ[(Probe.law η p).toMeasure]
      fun ω => ∏ i, (Joint.probeScale η p * (c i * ω (g i)))) :
    (Wick.plane (Probe.law η p)).orthogonalProjectionOnto (complexVector F) =
      (∏ i, c i) • M.identification hμ ((Wick.actualPair h.2.1.reconstruction).word u) := by
  rw [← ordered_plane_reflect M hμ, ordered_reflect_vector hμ u g hu c hF, map_smul,
    map_smul, OPE.Buffered.Magnetic.identification_word h M hμ, Complex.coe_smul]
  rfl

end StressTensor.IsingIII.RadialSpin.Intrinsic
end
