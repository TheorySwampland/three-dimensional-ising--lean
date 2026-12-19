module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Section
public import StressTensor.IsingIII.OPE.Buffered.Magnetic
public import StressTensor.IsingIII.OPE.Buffered.Extension

/-! Two-sided identification from the original magnetic subfamily.
Each application of totality uses a genuine single-cut vector. Nothing
is assumed about the action of an external field at finite energy. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open OSReconstruction MeasureTheory Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped Topology InnerProductSpace ComplexConjugate

variable {n m : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open QFTInfra.Foundation.Tube QFTInfra.WickRotationReconstruction
open UniqueCFT UniqueCFT.GNS.Spectrum QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

namespace Block

variable {Λ : Type*} {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {J : JointField 2 (GNS.space R) Λ}
    {W : JointDistribution 2 Λ} {σ : Λ} {a b : ℝ}

def scalar (σ : Λ) (X : Config 2 n) : Block Λ := ⟨n,fun _ => σ,X⟩

abbrev Sample := Σ n : ℕ, {X : Config 2 n // Magnetic.Ordered X}

/-- Put a positive test configuration on the far side of a cut. -/
def outgoing (a : ℝ) (X : Config 2 n) : Config 2 n := fun i => X i + a • Radial.axis 0

/-- Put the reversed reflected configuration on the near side of the cut. -/
def incoming (a : ℝ) (X : Config 2 n) : Config 2 n :=
  fun i => Wick.timeMirror.motion (X i.rev) + a • Radial.axis 0

theorem outgoing_after (σ : Λ) (a : ℝ) {X : Config 2 n} (hX : Magnetic.Ordered X) :
    (scalar σ (outgoing a X)).After a := by
  change (StrictMono fun i : Fin n => outgoing a X i 0) ∧ ∀ i : Fin n, a < outgoing a X i 0
  have he (i : Fin n) : outgoing a X i 0 = X i 0 + a := by simp [outgoing, Radial.axis]
  refine ⟨fun i j hij => ?_,fun i => ?_⟩
  · simp only [he]
    exact add_lt_add_left (hX.2 hij) a
  · simpa only [he, lt_add_iff_pos_left] using hX.1 i

theorem incoming_before (σ : Λ) (a : ℝ) {X : Config 2 n} (hX : Magnetic.Ordered X) :
    (scalar σ (incoming a X)).Before a := by
  change (StrictMono fun i : Fin n => incoming a X i 0) ∧ ∀ i : Fin n, incoming a X i 0 < a
  have he (i : Fin n) : incoming a X i 0 = -(X i.rev 0) + a := by
    simp [incoming, Radial.axis, Wick.timeMirror_apply,
      QFTInfra.OsterwalderSchraderAxiom.timeReflection]
  refine ⟨fun i j hij => ?_,fun i => ?_⟩
  · simp only [he]
    exact add_lt_add_left (neg_lt_neg (hX.2 (Fin.rev_lt_rev.mpr hij))) a
  · rw [he]
    exact add_lt_of_neg_left _ (neg_lt_zero.mpr (hX.1 i.rev))

theorem future_outgoing (a : ℝ) (X : Config 2 n) : future a (outgoing a X) = X := by
  funext i
  exact add_sub_cancel_right _ _

theorem past_incoming (a : ℝ) (X : Config 2 n) : past a (incoming a X) = X := by
  funext i j
  by_cases hj : j = 0 <;> simp [past, incoming, Wick.timeMirror_apply,
    QFTInfra.OsterwalderSchraderAxiom.timeReflection, hj]

variable (h : IsMagneticCFTLimit ν z μ R Δ) (hJ : J.IsRegular) (hW : J.Represents W)
    (hσ : ∀ v : List RealTest, J.vector (v.map fun f => (σ, JointField.complexify f)) =
      GNS.vector R v) (hadj : J.adjoint σ = σ)

include hσ in
theorem right_scalar {X : Config 2 n} (hX : (scalar σ X).After a) :
    right hJ hW a (scalar σ X) = Magnetic.vector h (future a X) :=
  (magnetic_label h hJ hW hσ hX.ordered).symm

include hσ hadj in
theorem left_scalar {X : Config 2 n} (hX : (scalar σ X).Before a) :
    left hJ hW a (scalar σ X) = Magnetic.vector h (past a X) := by
  have he : adjoint J (scalar σ X) = (fun _ : Fin n => σ) := funext fun _ => hadj
  rw [left, he]
  exact (magnetic_label h hJ hW hσ hX.ordered).symm

theorem samples_total :
    Wick.Total (fun u : Sample => Magnetic.vector h u.2.val) := by
  refine Magnetic.total_open h (fun k => {X : Config 2 k | Magnetic.Ordered X})
    (fun _ => Magnetic.isOpen_ordered) ?_ (fun _ _ hX => hX)
  intro k
  obtain ⟨Y,hY⟩ := UniqueCFT.Tube.ordered_nonempty k
  exact ⟨Y, fun i => (hY i).1,fun i j hij => (hY i).2 j hij⟩

include hσ hadj in
/-- A bounded matrix measured on all magnetic exteriors is the
matrix of the same middle word with arbitrary strict exteriors. -/
theorem extend (hs : JointSpectralSupport W) (hab : a < b)
    {M : Block Λ} (hM : M.Between a b) (B : GNS.space R →L[ℂ] GNS.space R)
    (hmag : ∀ {n m : ℕ} (Y : Config 2 n) (Z : Config 2 m),
      (scalar σ Y).Before a → (scalar σ Z).After b →
      read W (scalar σ Y ++ (M ++ scalar σ Z)) =
        ⟪Magnetic.vector h (past a Y),B (Magnetic.vector h (future b Z))⟫_ℂ)
    {L P : Block Λ} (hL : L.Before a) (hP : P.After b) :
    read W (L ++ (M ++ P)) = ⟪left hJ hW a L,B (right hJ hW b P)⟫_ℂ := by
  let A : {L : Block Λ // L.Before a} → GNS.space R := fun X => left hJ hW a X.val
  let C : {P : Block Λ // P.After b} → GNS.space R := fun X => right hJ hW b X.val
  let i : Sample → {L : Block Λ // L.Before a} :=
    fun X => ⟨_,incoming_before σ a X.2.property⟩
  let j : Sample → {P : Block Λ // P.After b} :=
    fun X => ⟨_,outgoing_after σ b X.2.property⟩
  let K := fun (X : {L : Block Λ // L.Before a}) (Y : {P : Block Λ // P.After b}) =>
    read W (X.val ++ (M ++ Y.val))
  refine extend_matrix A C i j K B ?_ ?_ ?_ ?_ ?_ ⟨L,hL⟩ ⟨P,hP⟩
  · have he : A ∘ i = fun X : Sample => Magnetic.vector h X.2.val := by
      funext X
      exact (left_scalar h hJ hW hσ hadj (incoming_before σ a X.2.property)).trans
        (congrArg (Magnetic.vector h) (past_incoming a X.2.val))
    rw [he]
    exact samples_total h
  · have he : C ∘ j = fun X : Sample => Magnetic.vector h X.2.val := by
      funext X
      exact (right_scalar h hJ hW hσ (outgoing_after σ b X.2.property)).trans
        (congrArg (Magnetic.vector h) (future_outgoing b X.2.val))
    rw [he]
    exact samples_total h
  · exact fun X => ⟨left hJ hW b ((i X).val ++ M),
      fun Y => cut_after hJ hW hs hab (i X).property hM Y.property⟩
  · exact fun Y => ⟨right hJ hW a (M ++ Y.val),
      fun X => cut_before hJ hW hs hab X.property hM Y.property⟩
  intro X Y
  have hi := incoming_before σ a X.2.property
  have hj := outgoing_after σ b Y.2.property
  exact (hmag _ _ hi hj).trans (by
    rw [← left_scalar h hJ hW hσ hadj hi, ← right_scalar h hJ hW hσ hj])

#check @left_scalar
#print axioms left_scalar
#check @right_scalar
#print axioms right_scalar
#check @samples_total
#print axioms samples_total
#check @extend
#print axioms extend

end Block

end StressTensor.IsingIII.OPE.Buffered.Tube
end
