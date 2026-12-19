module

public import QFTInfra.WightmanAxiom.JointField
public import StressTensor.IsingIII.RealTime.Chain.Shift
public import StressTensor.IsingIII.RealTime.Tensor
public import StressTensor.IsingIII.RealTime.Conservation.Main

/-! The magnetic field and the nine real stress components on the
same invariant energy domain. The empty label denotes the original
magnetic field. The adjoint rule is ordinary test conjugation because
the two tensor phases are already included in the physical matrices. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero join_succ foot foot_join join_foot)
open scoped InnerProductSpace ComplexConjugate SchwartzMap
open QFTInfra.WightmanAxiom (JointField JointDistribution JointSpectralSupport)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}

abbrev Label := Option Index

def PointMatrix.smearing (P : PointMatrix R) : 𝓢(Point 2, ℂ) →ₗ[ℂ] Module.End ℂ (domain R) where
  toFun := P.action
  map_add' f g := LinearMap.ext fun x => Subtype.ext (P.test_add f g x.property)
  map_smul' c f := LinearMap.ext fun x => Subtype.ext (P.test_smul c f x.property)

namespace Source

variable (D : Source h p ha) (M : Unit.Model μ R p) {n : ℕ}

def letter : Label → PointMatrix R
  | none => Chain.magneticMatrix h ha M
  | some a => D.matrix M a.1 a.2

theorem letter_hermitian (l : Label) : (D.letter M l).Hermitian := by
  cases l with
  | none => exact Chain.magneticMatrix_hermitian h ha M
  | some a => exact D.hermitian M a.1 a.2

theorem letter_spatial (l : Label) : (D.letter M l).Spatial := by
  cases l with
  | none => exact Chain.magneticMatrix_spatial h ha M
  | some a => exact D.spatial M a.1 a.2

def joint : JointField 2 (GNS.space R) Label where
  domain := domain R
  vacuum := ⟨GNS.vacuum R, GNS.vector_smooth R Diamond.time []⟩
  act l := (D.letter M l).smearing
  adjoint := id

theorem joint_domain : (D.joint M).domain = domain R := rfl

theorem joint_vacuum : (D.joint M).vacuum.val = GNS.vacuum R := rfl

theorem joint_act (l : Label) (f : 𝓢(Point 2, ℂ)) (x : (D.joint M).domain) :
    ((D.joint M).act l f x).val = (D.letter M l).field f x.val := rfl

theorem joint_magnetic (f : 𝓢(Point 2, ℂ)) (x : (D.joint M).domain) :
    ((D.joint M).act none f x).val = Chain.magneticField h ha M f x.val := rfl

theorem joint_stress (i j : Fin 3) (f : 𝓢(Point 2, ℂ)) (x : (D.joint M).domain) :
    ((D.joint M).act (some (i,j)) f x).val = D.stress M i j f x.val := rfl

theorem joint_tensor (f : Window) (x : (D.joint M).domain) :
    (∑ a : Index, ((D.joint M).act (some a) (coordinate a f) x).val) =
      D.tensorField M f x.val := (D.tensor_apply M f x.property).symm

theorem joint_cons (l : Label) (f : 𝓢(Point 2, ℂ)) (w : List (JointField.Letter 2 Label)) :
    (D.joint M).vector ((l,f) :: w) =
      (D.letter M l).field f ((D.joint M).vector w) := by
  rw [JointField.vector, JointField.word, List.map_cons, List.prod_cons]
  rfl

theorem joint_word (l : Fin n → Label) (f : Fin n → 𝓢(Point 2, ℂ)) :
    (D.joint M).wordVector l f = Word.vector (fun i => D.letter M (l i)) f 0 := by
  induction n with
  | zero =>
    rw [JointField.wordVector, List.ofFn_zero]
    rfl
  | succ n ih =>
    rw [JointField.wordVector, List.ofFn_succ, D.joint_cons, Word.vector_succ, Pi.zero_apply,
      Tube.Z_zero]
    exact congrArg ((D.letter M (l 0)).field (f 0)) (ih (Fin.tail l) (Fin.tail f))

theorem joint_original (v : List RealTest) :
    (D.joint M).vector (v.map fun f => (none, JointField.complexify f)) = GNS.vector R v := by
  induction v with
  | nil => rfl
  | cons f v ih =>
    rw [List.map_cons, D.joint_cons, ih]
    exact Chain.magnetic_word h ha M f v

theorem joint_cyclic :
    Dense (Submodule.span ℂ (Set.range (D.joint M).vector) : Set (GNS.space R)) := by
  apply (GNS.dense_domain R).mono
  rw [Chain.polynomial_span]
  apply Submodule.span_mono
  rintro _ ⟨v,rfl⟩
  exact ⟨_, D.joint_original M v⟩

theorem joint_regular : (D.joint M).IsRegular where
  unit := Word.vacuum_norm R
  dense := domain_dense R
  cyclic := D.joint_cyclic M
  involutive _ := rfl
  continuous l x := (D.letter M l).test_continuous x.property
  adjoint l f x y := by
    rw [D.joint_act, D.joint_act, ← inner_conj_symm, (D.letter_hermitian M l).pair f
      y.property x.property, inner_conj_symm]
    rfl

theorem joint_moment (f : Fin n → 𝓢(Point 2, ℂ)) :
    ⟪(D.joint M).vacuum.val, (D.joint M).wordVector (fun _ => none) f⟫_ℂ =
      R.W n (SchwartzMap.productTensor f) := by
  rw [D.joint_word]
  exact Chain.magnetic_scalar_zero h ha M f

theorem joint_translation (l : Label) (f : 𝓢(Point 2, ℂ)) (v : Point 2)
    (x : (D.joint M).domain) :
    GNS.translation R v ((D.joint M).act l f x).val =
      (D.letter M l).field (f.compSubConstCLM ℂ v) (GNS.translation R v x.val) :=
  (D.letter M l).field_translation (D.letter_spatial M l) f v x.property

theorem joint_loss (l : Label) (f : 𝓢(Point 2, ℂ)) (x : (D.joint M).domain) (k : ℕ) :
    graphNorm k ((D.joint M).act l f x).val ≤
      (D.letter M l).constant k * Oscillation.testSize (k+5) f * graphNorm (k+3) x.val :=
  (D.letter M l).loss f x.property k

theorem joint_conserved (j : Fin 3) (f : 𝓢(Point 2, ℂ)) (x : (D.joint M).domain) :
    ((D.joint M).act (some (0,j)) (Conservation.test 0 f) x).val =
      ∑ k : Fin 2, ((D.joint M).act (some (k.succ,j)) (Conservation.test k.succ f) x).val :=
  Conservation.conserved D M j f x.property

theorem joint_symmetric (i j : Fin 3) (f : 𝓢(Point 2, ℂ)) (x : (D.joint M).domain) :
    (D.joint M).act (some (i,j)) f x = (D.joint M).act (some (j,i)) f x :=
  Subtype.ext (Conservation.symmetric D M i j f x.property)

theorem joint_traceless (f : 𝓢(Point 2, ℂ)) (x : (D.joint M).domain) :
    ((D.joint M).act (some (0,0)) f x).val =
      ∑ k : Fin 2, ((D.joint M).act (some (k.succ,k.succ)) f x).val :=
  Conservation.traceless D M f x.property

end Source
end StressTensor.IsingIII.RealTime
end
