module

public import QFTInfra.WightmanAxiom.CovariantTensor
public import UniqueCFT.Field.GNS.Unitary
public import StressTensor.IsingIII.FieldIdentity.Polynomial

/-! # Fixing joint implementers from the original magnetic representation -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.FieldIdentity

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped InnerProductSpace Topology ComplexConjugate

open QFTInfra.WightmanAxiom (JointField)

variable {R : WightmanFamily 2} {Λ : Type*} {J : JointField 2 (GNS.space R) Λ}
    {σ : Λ} {S : JointField.TensorLabel 2 Λ}
    {U V : GNS.space R ≃ₗᵢ[ℂ] GNS.space R}

/-- The original magnetic words distinguish bounded operators on their
physical Hilbert space. -/
theorem unitary_of_words
    (he : ∀ v : List RealTest, U (GNS.vector R v) = V (GNS.vector R v)) :
    U = V := by
  have huv : U.toContinuousLinearEquiv.toContinuousLinearMap =
      V.toContinuousLinearEquiv.toContinuousLinearMap :=
    GNS.Family.ext_on_vectors (m := GNS.family R) he
  exact LinearIsometryEquiv.ext fun x => DFunLike.congr_fun huv x

/-- The test transformation on each letter determines the unitary on
all magnetic words in the original order. -/
theorem magnetic_action (hm : ∀ v : List RealTest,
      J.vector (v.map fun f => (σ, JointField.complexify f)) = GNS.vector R v)
    (U : GNS.space R ≃ₗᵢ[ℂ] GNS.space R) (hv : U J.vacuum.val = J.vacuum.val)
    (F : RealTest → RealTest)
    (ha : ∀ (f : RealTest) (x y : J.domain), U x.val = y.val →
      U (J.act σ (JointField.complexify f) x).val =
        (J.act σ (JointField.complexify (F f)) y).val)
    (v : List RealTest) : U (GNS.vector R v) = GNS.vector R (v.map F) := by
  rw [← hm, ← hm]
  induction v with
  | nil => exact hv
  | cons f v ih =>
    simp only [List.map_cons, JointField.vector, JointField.word, List.prod_cons]
    exact ha f _ _ ih

theorem translation_eq (hm : ∀ v : List RealTest,
      J.vector (v.map fun f => (σ, JointField.complexify f)) = GNS.vector R v)
    (a : Point 2) (hp : J.Preserves U) (ht : J.Translates U a σ) :
    U = GNS.translationUnitary R a := by
  apply unitary_of_words
  intro v
  rw [GNS.translationUnitary_apply, GNS.translation_vector]
  exact magnetic_action hm U hp.vacuum (GNS.shift a)
    (fun f => ht _ _ (fun _ => rfl)) v

/-- A joint translation implementer may initially depend on the
displacement. The magnetic action fixes it without a group assumption. -/
theorem fixed_translations (hm : ∀ v : List RealTest,
      J.vector (v.map fun f => (σ, JointField.complexify f)) = GNS.vector R v)
    (ht : ∀ a : Point 2, ∃ U, J.Preserves U ∧ J.Translates U a σ ∧
      ∀ i j, J.Translates U a (S i j)) (a : Point 2) :
    J.Preserves (GNS.translationUnitary R a) ∧
      J.Translates (GNS.translationUnitary R a) a σ ∧
      ∀ i j, J.Translates (GNS.translationUnitary R a) a (S i j) := by
  obtain ⟨U,hp,hu,hs⟩ := ht a
  rw [← translation_eq hm a hp hu]
  exact ⟨hp,hu,hs⟩

end StressTensor.IsingIII.FieldIdentity
