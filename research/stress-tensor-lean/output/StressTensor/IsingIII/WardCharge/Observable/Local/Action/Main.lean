module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Action.Transfer

/-! The geometric weak derivative on the original joint domain.
The left spectator can be any vector in that domain. Only the acted-on
letter and the right word need to be in the chosen local algebra. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local

open Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open FieldIdentity (LocalWord)
open StarCore (Magnetic magneticWord pairSpan HasPairCore LocalSlot)
open scoped Topology InnerProductSpace ComplexConjugate

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw} {Δ : ℝ}
    {R : WightmanFamily 2} {Label : Type*} {O : Set (Point 2)}
    {J : JointField 2 (GNS.space R) Label} {σ : Label}
    {U : OneParameterUnitaryGroup (GNS.space R)} {Q : Module.End ℂ J.domain}
    {w : List (JointField.Letter 2 Label)}

theorem derivative_of_affiliated_word (h : IsMagneticCFTLimit ν z μ R Δ)
    (hJ : J.IsRegular) (hm : Magnetic J σ) (ho : HasPairCore R O)
    (hu : LocalOrbits U O) (hq : Paired Q Q) (ha : MagneticAction J σ O U Q)
    (hw : JointField.IsLocalWord O w)
    (hf : ∀ a ∈ w, J.AffiliatedOn a.1 O (Edge.localAlg R O) ∨
      J.AffiliatedOn (J.adjoint a.1) O (Edge.localAlg R O)) :
    HasDerivAt (fun t => U.U t (J.vector w)) (variation Q (J.word w) J.vacuum).val 0 :=
  derivative_of_local_word h hJ hm ho hu hq ha (StarCore.localSlots_of_word hJ hw hf)

/-- Weak action on any contiguous block, with the local charge absent
from the definition of the scalar curve being differentiated. -/
theorem derivative_of_block (h : IsMagneticCFTLimit ν z μ R Δ)
    (hJ : J.IsRegular) (hm : Magnetic J σ) (ho : HasPairCore R O)
    (hu : LocalOrbits U O) (hq : Paired Q Q) (ha : MagneticAction J σ O U Q)
    {u : List (JointField.Letter 2 Label)}
    (hw : ∀ a ∈ u ++ w, LocalSlot J (Edge.localAlg R O) a) (ξ : J.domain) :
    HasDerivAt (weakOrbit U (J.word u) (J.word (J.starWord u)) ξ (J.word w J.vacuum))
      ⟪ξ.val, (variation Q (J.word u) (J.word w J.vacuum)).val⟫_ℂ 0 := by
  have hd := derivative_of_local_word h hJ hm ho hu hq ha hw
  rw [JointField.vector, word_append] at hd
  have hb := derivative_of_local_word h hJ hm ho hu hq ha
    (w := w) (fun a hmem => hw a (List.mem_append.mpr (Or.inr hmem)))
  exact weakOrbit_derivative (word_paired hJ u) hd hb ξ

/-- Geometric action on one slot. In particular, taking the left input
to be an adjoint word gives the vacuum matrix element with spectators. -/
theorem derivative_of_letter (h : IsMagneticCFTLimit ν z μ R Δ)
    (hJ : J.IsRegular) (hm : Magnetic J σ) (ho : HasPairCore R O)
    (hu : LocalOrbits U O) (hq : Paired Q Q) (ha : MagneticAction J σ O U Q)
    (a : JointField.Letter 2 Label) (hw : JointField.IsLocalWord O (a :: w))
    (hf : ∀ b ∈ a :: w, J.AffiliatedOn b.1 O (Edge.localAlg R O) ∨
      J.AffiliatedOn (J.adjoint b.1) O (Edge.localAlg R O)) (ξ : J.domain) :
    HasDerivAt (weakOrbit U (J.act a.1 a.2)
      (J.act (J.adjoint a.1) (JointField.conjugate a.2)) ξ (J.word w J.vacuum))
      ⟪ξ.val, (variation Q (J.act a.1 a.2) (J.word w J.vacuum)).val⟫_ℂ 0 := by
  have hd := derivative_of_block h hJ hm ho hu hq ha (u := [a]) (w := w)
    (StarCore.localSlots_of_word hJ hw hf) ξ
  simpa only [JointField.starWord, List.reverse_singleton, List.map_singleton,
    JointField.word, List.prod_singleton] using hd

/-- The strong derivative is the finite sum of single-letter
commutator insertions on the invariant domain. -/
theorem derivative_sum (h : IsMagneticCFTLimit ν z μ R Δ)
    (hJ : J.IsRegular) (hm : Magnetic J σ) (ho : HasPairCore R O)
    (hu : LocalOrbits U O) (hq : Paired Q Q) (ha : MagneticAction J σ O U Q)
    {n : ℕ} (l : Fin n → Label) (f : Fin n → SchwartzMap (Point 2) ℂ)
    (hw : ∀ i, LocalSlot J (Edge.localAlg R O) (l i, f i)) :
    let A := fun i => J.act (l i) (f i)
    HasDerivAt (fun t => U.U t (J.wordVector l f))
      (∑ i, ((List.ofFn (Function.update A i (variation Q (A i)))).prod J.vacuum).val) 0 := by
  let u := List.ofFn fun i => (l i, f i)
  have hs : ∀ a ∈ u, LocalSlot J (Edge.localAlg R O) a := by
    intro a hmem
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hmem
    exact hw i
  have hd := derivative_of_local_word h hJ hm ho hu hq ha hs
  refine hd.congr_deriv ?_
  simp only [u,JointField.word,List.map_ofFn,Function.comp_def,variation_prod,
    LinearMap.sum_apply,Submodule.coe_sum]

end StressTensor.IsingIII.WardCharge.Observable.Local
end
