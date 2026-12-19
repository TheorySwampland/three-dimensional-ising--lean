module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Ward.Definition.Action
public import StressTensor.IsingIII.WardCharge.Observable.Local.Action.Main
import UniqueCFT.Field.GNS.Word

/-! The derivative of a weak reading at a letter is the corresponding
term of the strong derivative. The prefix is moved across the inner
product by its reversed formal adjoint on the common domain. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTInfra.Foundation.Minkowski (openFutureCone)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime (doubleCone)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Ward
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped InnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw} {Δ : ℝ}
    {R : WightmanFamily 2} {Λ : Type*} {n : ℕ}
    {Y : JointField 2 (GNS.space R) Λ} {σ : Λ}

/-- Split the ordered product at an arbitrary replacement, without
commuting any of its other factors. -/
theorem word_update_product {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : JointField 2 H Λ) (a : Fin n → JointField.Letter 2 Λ)
    (i : Fin n) (P : Module.End ℂ J.domain) :
    (List.ofFn (Function.update (fun j => J.act (a j).1 (a j).2) i P)).prod =
      J.word ((List.ofFn a).take i.val) * (P * J.word ((List.ofFn a).drop (i.val + 1))) := by
  rw [← GNS.cut_update, List.prod_append, List.prod_cons]
  simp only [GNS.leftWord, GNS.rightWord, List.reverse_reverse, Fin.val_castSucc,
    Fin.val_succ, JointField.word, List.map_take, List.map_drop, List.map_ofFn, Function.comp_def]

/-- A fixed interior slot is differentiated using the two adjacent
suffixes. The spectator vector is arbitrary in the joint domain. -/
theorem derivative_of_weakSlot (h : IsMagneticCFTLimit ν z μ R Δ) (hY : Y.IsRegular)
    (hm : StarCore.Magnetic Y σ) {O : Set (Point 2)} (ho : StarCore.HasPairCore R O)
    {U : OneParameterUnitaryGroup (GNS.space R)} (hu : LocalOrbits U O)
    {Q : Module.End ℂ Y.domain} (hq : Paired Q Q) (ha : MagneticAction Y σ O U Q)
    (l : Fin n → Λ) (f : Fin n → RealTest)
    (hs : ∀ i, StarCore.LocalSlot Y (Edge.localAlg R O) (l i, JointField.complexify (f i)))
    (i : Fin n) (ξ : Y.domain) :
    let A := fun j => Y.act (l j) (JointField.complexify (f j))
    HasDerivAt (weakSlot Y U.U l f i ξ)
      ⟪ξ.val, ((List.ofFn (Function.update A i (variation Q (A i)))).prod Y.vacuum).val⟫_ℂ 0 := by
  let a := fun j => (l j, JointField.complexify (f j))
  let w := (List.ofFn a).drop (i.val + 1)
  let v := (List.ofFn a).take i.val
  have he : [a i] ++ w = (List.ofFn a).drop i.val := (GNS.rightWord_castSucc a i).symm
  have hs' : ∀ b ∈ [a i] ++ w, StarCore.LocalSlot Y (Edge.localAlg R O) b := by
    rw [he]
    intro b hb
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (List.drop_subset i.val _ hb)
    exact hs j
  have hd := derivative_of_block h hY hm ho hu hq ha (u := [a i]) (w := w) hs'
    (Y.word (Y.starWord v) ξ)
  simp only [JointField.starWord, List.reverse_singleton, List.map_singleton,
    JointField.word, List.prod_singleton] at hd
  refine hd.congr_deriv ?_
  let P := variation Q (Y.act (a i).1 (a i).2)
  rw [word_update_product Y a i P]
  exact (word_paired hY v ξ (P (Y.word w Y.vacuum))).symm

end StressTensor.IsingIII.WardCharge.Observable.Local
end
