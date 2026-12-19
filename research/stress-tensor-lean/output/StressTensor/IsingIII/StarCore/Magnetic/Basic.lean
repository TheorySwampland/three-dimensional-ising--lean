module

public import StressTensor.IsingIII.StarCore.Affiliation
public import StressTensor.IsingIII.FieldIdentity.Polynomial

/-! A magnetic component of a joint field is identified by its words
on the vacuum. This identification leaves the common operator domain
unspecified beyond the requirements on the joint field. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.StarCore

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D UniqueCFT UniqueCFT.GNS.Spectrum
open scoped ComplexConjugate InnerProductSpace

variable {Label : Type*} {R : WightmanFamily 2}

/-- A real magnetic smearing considered as a letter of the joint field. -/
def magneticLetter (σ : Label) (f : RealTest) : JointField.Letter 2 Label :=
  (σ, JointField.complexify f)

/-- Embed a word of real tests in the magnetic component, in its original order. -/
def magneticWord (σ : Label) (v : List RealTest) : List (JointField.Letter 2 Label) :=
  v.map (magneticLetter σ)

/-- The component is Hermitian and has exactly the original magnetic vacuum vectors. -/
def Magnetic (J : JointField 2 (GNS.space R) Label) (σ : Label) : Prop :=
  J.adjoint σ = σ ∧ ∀ v : List RealTest, J.vector (magneticWord σ v) = GNS.vector R v

theorem magnetic_real (f : RealTest) :
    JointField.conjugate (JointField.complexify f) = JointField.complexify f :=
  SchwartzMap.ext fun x => Complex.conj_ofReal (f x)

theorem magnetic_tsupport (f : RealTest) :
    tsupport ⇑(JointField.complexify f) = tsupport ⇑f := by
  unfold tsupport
  congr 1
  ext x
  change (f x : ℂ) ≠ 0 ↔ f x ≠ 0
  simp

theorem magneticWord_local (σ : Label) {O : Set (Point 2)} {v : List RealTest}
    (hv : FieldIdentity.LocalWord O v) : JointField.IsLocalWord O (magneticWord σ v) := by
  intro a ha
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ha
  change HasCompactSupport ⇑(JointField.complexify f) ∧ tsupport ⇑(JointField.complexify f) ⊆ O
  rw [HasCompactSupport, magnetic_tsupport]
  exact hv f hf

variable {J : JointField 2 (GNS.space R) Label} {σ : Label}

theorem Magnetic.vacuum (hm : Magnetic J σ) : J.vacuum.val = GNS.vacuum R :=
  hm.2 []

/-- In a magnetic word the star operation simply reverses the list of real tests. -/
theorem starWord_magnetic (hm : Magnetic J σ) (v : List RealTest) :
    J.starWord (magneticWord σ v) = magneticWord σ v.reverse := by
  simp only [JointField.starWord, magneticWord, ← List.map_reverse, List.map_map]
  refine List.map_congr_left fun f _ => ?_
  simp only [Function.comp_apply, magneticLetter, hm.1, magnetic_real]

/-- The common-domain action on a magnetic polynomial word is fixed
by the vacuum word identity one letter higher. -/
theorem Magnetic.cons (hm : Magnetic J σ) (f : RealTest) (v : List RealTest) :
    (J.act σ (JointField.complexify f) (J.word (magneticWord σ v) J.vacuum)).val =
      GNS.vector R (f :: v) := by
  rw [← hm.2 (f :: v)]
  symm
  change J.vector (magneticLetter σ f :: magneticWord σ v) = _
  rw [JointField.vector, JointField.word, List.map_cons, List.prod_cons]
  rfl

end StressTensor.IsingIII.StarCore
end
