module

public import StressTensor.Lower.Radial.Coarse
public import StressTensor.Extraction.Shape
public import StressTensor.Native.Scale
import UniqueCFT.Conformal.Spectrum.Dilation

/-! The single unit-radius window determines all its ambient translates
and scaled copies. Both translation of the center and the magnetic
change of scale act on the original test functions. -/

@[expose] public section
noncomputable section
namespace StressTensor.Lower.Radial

open MeasureTheory Filter QFTInfra.Foundation UniqueCFT.Radial UniqueCFT.Coupling
open UniqueCFT.GNS.Spectrum.Edge (Supported supported_precompose supported_scaleTest)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ r c : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {x : Point 2} {f : RealTest} {S : Ward.Reading}

def transport (Δ : ℝ) (x : Point 2) (r : ℝ) (f : RealTest) : RealTest :=
  UniqueCFT.Diamond.scaleTest Δ (-Real.log r) (f.compSubConstCLM ℝ (-x))

theorem transport_apply (Δ : ℝ) (x : Point 2) (hr : 0 < r) (f : RealTest) (y : Point 2) :
    transport Δ x r f y = (r ^ (Δ-3))⁻¹ * f (r • y + x) := by
  rw [transport,UniqueCFT.Diamond.scaleTest_apply,neg_neg,Real.exp_log hr,
    SchwartzMap.compSubConstCLM_apply,sub_neg_eq_add,neg_mul,Real.exp_neg,
    Real.rpow_def_of_pos hr]

theorem transport_outside (Δ : ℝ) (hr : 0 < r) (hf : HasCompactSupport ⇑f)
    (he : tsupport ⇑f ⊆ outsideAt x r) :
    HasCompactSupport ⇑(transport Δ x r f) ∧ tsupport ⇑(transport Δ x r f) ⊆ outside 1 := by
  have ha := (supported_precompose (Homeomorph.addRight (-x)) (O := outsideAt x r)
    (f := f) (f' := f.compSubConstCLM ℝ (-x)) (fun _ => rfl)).mp ⟨hf,he⟩
  have hs := (supported_scaleTest Δ (-Real.log r) _ _).mp ha
  refine hs.mono ?_
  rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
  change 1 < radius (Real.exp (-Real.log r) • (y-x))
  rwa [Real.exp_neg,Real.exp_log hr,radius_scale (inv_pos.mpr hr),lt_inv_mul_iff₀ hr,mul_one]

theorem transport_vector (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hm : Magnetic μ Δ) (x : Point 2) (r : ℝ) (f g : RealTest) :
    unplace hμ hm.scale x r (hm.vector f g) =
      hm.vector (transport Δ x r f) (transport Δ x r g) := by
  have he : shiftLp hμ (-x) (hm.vector f g) =ᵐ[μ.toMeasure]
      fun ω => shift (-x) ω f * shift (-x) ω g :=
    (shift_ae hμ (-x) _).trans
      ((shift_preserving hμ (-x)).quasiMeasurePreserving.ae_eq_comp (hm.vector_ae f g))
  apply Lp.ext
  refine ((move_ae hm.scale (Real.log r) _).trans
    ((sample_preserving hm.scale (Real.log r)).quasiMeasurePreserving.ae_eq_comp he)).trans ?_
  refine EventuallyEq.trans (Eventually.of_forall fun ω => ?_) (hm.vector_ae _ _).symm
  simp only [Function.comp_apply,shift_apply,UniqueCFT.Radial.sample_apply,transport]

/-- Covariance restricted to translated copies of a single radial tensor
window with two exterior magnetic arguments. -/
def Similarity (Δ : ℝ) (S : Ward.Reading) : Prop :=
  ∀ (f : Fin 2 → RealTest), IsCompactFamily f →
    ∀ r : ℝ, 0 < r → ∀ x : Point 2, (∀ i, tsupport ⇑(f i) ⊆ outsideAt x r) →
    ∀ A : Tensor, A.IsSymm →
      S 2 (fun y => Bump.centered r x y • A) f =
        (r^3)⁻¹ * S 2 (fun y => Bump.φ 1 y • A) (fun i => transport Δ x r (f i))

/-- Evaluation of the original unit window in the given field units. -/
def UnitValue (hm : Magnetic μ Δ) (Q : Native.Shape hμ) (S : Ward.Reading) (c : ℝ) : Prop :=
  ∀ (f : Fin 2 → RealTest) (hf : IsCompactFamily f)
    (he : ∀ i, tsupport ⇑(f i) ⊆ outside 1) (A : Tensor), A.IsSymm →
      S 2 (fun y => Bump.φ 1 y • A) f =
        c^2 * Q.eval A ⟨hm.vector (f 0) (f 1),
          hm.vector_local (hf 0) (hf 1) (he 0) (he 1)⟩

theorem coarse_of_unit (hcf : IsConformalField μ Δ) (Q : Native.Shape hμ)
    (hu : UnitValue (Magnetic.of_tangent hμ hcf) Q S c) (hs : Similarity Δ S) :
    Coarse hcf Q.window S c := by
  let hm := Magnetic.of_tangent hμ hcf
  apply coarse_of_bump
  intro f hf r hr x he A hA
  have he' (i : Fin 2) : tsupport ⇑(f i) ⊆ outsideAt x r := fun y hy => he i y hy
  have ht (i : Fin 2) := transport_outside Δ hr (hf i) (he' i)
  have hg := hm.vector_local (hf 0) (hf 1) (he' 0) (he' 1)
  have hp : Q.eval A ⟨hm.vector (transport Δ x r (f 0)) (transport Δ x r (f 1)),
        hm.vector_local (ht 0).1 (ht 1).1 (ht 0).2 (ht 1).2⟩ =
      Q.readAt hcf.1 A hr hg :=
    congrArg (Q.eval A) (Subtype.ext (transport_vector hμ hm x r (f 0) (f 1)).symm)
  rw [hs f hf r hr x he' A hA,hu _ (fun i => (ht i).1) (fun i => (ht i).2) A hA]
  rw [hp,Q.readAt_scale hcf A hr hg,map_smul,real_inner_smul_left,mul_left_comm]
  rfl

end StressTensor.Lower.Radial
end
