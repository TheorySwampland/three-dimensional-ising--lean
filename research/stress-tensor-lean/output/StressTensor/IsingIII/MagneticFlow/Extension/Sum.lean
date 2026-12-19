module

public import StressTensor.IsingIII.MagneticFlow.Extension.Local
public import UniqueCFT.Field.Spectrum.Gram

/-! # Linear stress identities on arbitrary joint extensions -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.MagneticFlow

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped InnerProductSpace Topology ComplexConjugate

open QFTInfra.WightmanAxiom (JointField JointDistribution)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
  (ExtendsStress Label stressLabel)
open FieldIdentity (LocalWord)
open StarCore (Magnetic magneticWord)
open WardCharge.Observable.Local (Paired)
open scoped SchwartzMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Λ : Type*} {Y : JointField 2 H Λ} {J : JointField 2 H Label}
    {σ : Λ} {τ : JointField.TensorLabel 2 Λ} {V : JointDistribution 2 Λ}

theorem act_pair (hr : Y.IsRegular) (l : Λ) (f : 𝓢(Point 2, ℂ)) :
    Paired (Y.act l f) (Y.act (Y.adjoint l) (JointField.conjugate f)) :=
  Paired.symm (fun x y => (hr.adjoint l f x y).symm)

variable (hY : ExtendsStress J Y σ τ V)
include hY

/-- The one-sided stress input of the extension, expressed on the two
original domains. No identification of domain subtypes is involved. -/
theorem extension_word (i j : Fin 3) (f : 𝓢(Point 2, ℂ)) (v : List RealTest) :
    (Y.act (τ i j) f (Y.word (magneticWord σ v) Y.vacuum)).val =
      (J.act (stressLabel i j) f (J.word (magneticWord none v) J.vacuum)).val := by
  have he := hY.stress i j f v
  simp only [JointField.vector, JointField.word, List.map_cons, List.prod_cons] at he
  exact he

variable (ht : Wick.Total (J.scalarVector none))
include ht

theorem eq_of_magnetic {A A' B B' : Module.End ℂ Y.domain}
    (ha : Paired A A') (hb : Paired B B')
    (he : ∀ v, A (Y.word (magneticWord σ v) Y.vacuum) =
      B (Y.word (magneticWord σ v) Y.vacuum)) : A = B := by
  refine eq_of_total_pairs (fun v => Y.word (magneticWord σ v) Y.vacuum) ?_ ha hb he
  intro x hx
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  refine ht.induction (P := fun y => ⟪x,y⟫_ℂ = 0)
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
    ?_ (inner_zero_right _) (fun _ _ h₁ h₂ => by rw [inner_add_right,h₁,h₂,zero_add])
    (fun _ _ h₁ => by rw [inner_smul_right,h₁,mul_zero]) x
  intro v
  rw [← hY.magnetic]
  exact hx v

/-- A finite linear identity among arbitrary component testings of
the original stress extends to each input of the new joint field. -/
theorem extension_sum {ι : Type*} [Fintype ι] (i j : Fin 3) (f : 𝓢(Point 2, ℂ))
    (a b : ι → Fin 3) (g : ι → 𝓢(Point 2, ℂ))
    (he : ∀ x : J.domain, (J.act (stressLabel i j) f x).val =
      ∑ k, (J.act (stressLabel (a k) (b k)) (g k) x).val) (y : Y.domain) :
    (Y.act (τ i j) f y).val = ∑ k, (Y.act (τ (a k) (b k)) (g k) y).val := by
  have ha := act_pair hY.regular (τ i j) f
  have hb := paired_sum (fun k => act_pair hY.regular (τ (a k) (b k)) (g k))
  have hw : Y.act (τ i j) f = ∑ k, Y.act (τ (a k) (b k)) (g k) := by
    refine eq_of_magnetic hY ht ha hb fun v => Subtype.ext ?_
    rw [LinearMap.sum_apply, Submodule.coe_sum, extension_word hY, he]
    exact Finset.sum_congr rfl fun k _ => (extension_word hY _ _ _ _).symm
  rw [hw, LinearMap.sum_apply, Submodule.coe_sum]

/-- Transport symmetry, the Minkowski trace and all three columns of
the divergence simultaneously, including noncompact complex tests. -/
theorem conserved_of_extension (hc : J.ConservedTensor stressLabel) :
    Y.ConservedTensor τ where
  symmetric i j f := by
    have he : Y.act (τ i j) f = Y.act (τ j i) f := by
      refine eq_of_magnetic hY ht (act_pair hY.regular _ _)
        (act_pair hY.regular _ _) fun v => Subtype.ext ?_
      rw [extension_word hY, extension_word hY, hc.symmetric i j]
    exact fun x => DFunLike.congr_fun he x
  traceless f := extension_sum hY ht 0 0 f (Fin.succ : Fin 2 → Fin 3)
    Fin.succ (fun _ => f) (hc.traceless f)
  conserved j f := extension_sum hY ht 0 j _ (Fin.succ : Fin 2 → Fin 3)
    (fun _ => j) (fun k => LineDeriv.lineDerivOp (Pi.single k.succ 1 : Point 2) f)
    (hc.conserved j f)

end StressTensor.IsingIII.MagneticFlow
