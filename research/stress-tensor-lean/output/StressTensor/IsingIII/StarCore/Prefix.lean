module

public import StressTensor.IsingIII.StarCore.Joint
public import StressTensor.IsingIII.StarCore.Magnetic.Main

/-! A real magnetic word may be inserted before a joint word in the
same region. We keep both orders of composition on the common domain. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.StarCore

open Filter UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Entropy.PulseWord.Algebra
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D
open StressTensor.IsingIII.RealTime.Schur
open scoped Topology ComplexConjugate InnerProductSpace
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {Label : Type*} {R : WightmanFamily 2} {O : Set (Point 2)}
    {J : JointField 2 (GNS.space R) Label}
    {w : List (JointField.Letter 2 Label)}
variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw} {Δ : ℝ}
    {σ : Label} {v : List RealTest}

/-- For a magnetic word P and a joint word A this is the pair
(P† A Ω, A† P Ω). The original magnetic graph supplies every prefix slot. -/
theorem HasPairCore.prefix_pair (ho : HasPairCore R O)
    (h : IsMagneticCFTLimit ν z μ R Δ) (hJ : J.IsRegular) (hm : Magnetic J σ)
    (hv : FieldIdentity.LocalWord O v)
    (ha : ∀ a ∈ w, LocalSlot J (Edge.localAlg R O) a) :
    (J.vector (magneticWord σ v.reverse ++ w),
      J.vector (J.starWord w ++ magneticWord σ v)) ∈ (pairSpan R O).topologicalClosure := by
  have hr : FieldIdentity.LocalWord O v.reverse := fun f hf => hv f (List.mem_reverse.mp hf)
  have he : J.starWord (magneticWord σ v.reverse ++ w) =
      J.starWord w ++ magneticWord σ v := by
    have happ (u : List (JointField.Letter 2 Label)) :
        J.starWord (u ++ w) = J.starWord w ++ J.starWord u := by
      simp only [JointField.starWord, List.reverse_append, List.map_append]
    rw [happ, starWord_magnetic hm, List.reverse_reverse]
  rw [← he]
  apply ho.joint_word hm.vacuum
  intro a ha'
  exact (List.mem_append.mp ha').elim (magneticWord_slots h hJ hm hr a) (ha a)

/-- The two products are evaluated solely on the given invariant domain. -/
theorem HasPairCore.prefix_apply (ho : HasPairCore R O)
    (h : IsMagneticCFTLimit ν z μ R Δ) (hJ : J.IsRegular) (hm : Magnetic J σ)
    (hv : FieldIdentity.LocalWord O v)
    (ha : ∀ a ∈ w, LocalSlot J (Edge.localAlg R O) a) :
    ((J.word (magneticWord σ v.reverse) (J.word w J.vacuum)).val,
      (J.word (J.starWord w) (J.word (magneticWord σ v) J.vacuum)).val) ∈
        (pairSpan R O).topologicalClosure := by
  simpa only [JointField.vector, JointField.word, List.map_append, List.prod_append,
    mul_apply_eq_comp] using ho.prefix_pair h hJ hm hv ha

/-- It suffices to assume affiliation of either label at each slot of A. -/
theorem HasPairCore.prefix_local (ho : HasPairCore R O)
    (h : IsMagneticCFTLimit ν z μ R Δ) (hJ : J.IsRegular) (hm : Magnetic J σ)
    (hv : FieldIdentity.LocalWord O v) (hw : JointField.IsLocalWord O w)
    (ha : ∀ a ∈ w, J.AffiliatedOn a.1 O (Edge.localAlg R O) ∨
      J.AffiliatedOn (J.adjoint a.1) O (Edge.localAlg R O)) :
    ((J.word (magneticWord σ v.reverse) (J.word w J.vacuum)).val,
      (J.word (J.starWord w) (J.word (magneticWord σ v) J.vacuum)).val) ∈
        (pairSpan R O).topologicalClosure :=
  ho.prefix_apply h hJ hm hv (localSlots_of_word hJ hw ha)

end StressTensor.IsingIII.StarCore
end
