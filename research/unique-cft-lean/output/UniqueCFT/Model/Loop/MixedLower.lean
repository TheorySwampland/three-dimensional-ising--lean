module

public import UniqueCFT.Model.Loop.Fixed
public import UniqueCFT.Model.Loop.Diagonal
public import UniqueCFT.Lattice.Curve.Measured
public import UniqueCFT.Entropy.Curve.MixedPair
public import UniqueCFT.Entropy.Contact.Transfer

/-! Separated mixed readings of the original lattice dominate the
mutual information in the reconstructed plane. Only the recorded
regions require a cover of their frontiers. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Entropy Entropy.Planar Entropy.Pulse Entropy.Sweep GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open PulseWord.Algebra Filter Real Set

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {A L B Y P : Set ℂ}
    (h : FixedArmLimit hμ hR α t)

include h

theorem measured_lower
    (hoA : IsOpen A) (ha : Bornology.IsBounded A) (hoL : IsOpen L) (hl : Bornology.IsBounded L)
    (hoB : IsOpen B) (hb : Bornology.IsBounded B) (hoY : IsOpen Y) (hy : Bornology.IsBounded Y)
    (hcL : Narrow.CurveCover (frontier L)) (hcY : Narrow.CurveCover (frontier Y))
    (h₁ : Disjoint A L) (h₂ : Disjoint B Y)
    (hd : Disjoint (closure (A ∪ L)) (closure (B ∪ Y))) :
    FiniteInfo (GNS.vacuum R) (GNS.mixed hμ hR A L) (GNS.mixed hμ hR B Y) ∧
    ∀ x < mutualInfo (GNS.vacuum R) (GNS.mixed hμ hR A L) (GNS.mixed hμ hR B Y),
      ∀ᶠ n in atTop, x < Curve.measuredMean (planeLaw ν) (exp (t n)) A L B Y := by
  let D := canonical (ν := ν) hμ
  rw [GNS.mixed_eq hμ hR D hoA,GNS.mixed_eq hμ hR D hoB,← Wick.orientedPlane_vacuum hμ hR,
    finiteInfo_represent _ (norm_vacuum _ _),mutualInfo_represent _ (norm_vacuum _ _)]
  exact ContactTransfer.measured_lower D h.field (tendsto_exp_atTop.comp h.late)
    (.of_forall fun j => exp_neg (t j)) (fun _ => exp_pos _)
    hoA ha hoL hl hoB hb hoY hy hcL hcY h₁ h₂ hd

theorem mixed_lower (hp : IsOpen P) (hp' : Bornology.IsBounded P)
    (hc : Narrow.CurveCover (frontier P)) (hb : IsOpen B) (hb' : Bornology.IsBounded B)
    (hi : Disjoint P B) :
    Curve.MixedLower (Pinned.regionProfile (planeLaw ν)) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) P B := by
  intro X hx hx' hd
  have he := h.measured_lower hx hx' isOpen_empty Bornology.isBounded_empty hb hb' hp hp'
    (by rw [frontier_empty]; exact Narrow.CurveCover.empty) hc (disjoint_empty _) hi.symm
    (by rw [union_empty,union_comm B]; exact hd)
  rw [GNS.mixed,GNS.join_diagonal_empty] at he
  refine ⟨he.1,fun y hy => ?_⟩
  filter_upwards [he.2 y hy] with n hn
  rw [Function.comp_apply,Curve.mixedPair_measured _ (exp_pos _) ⟨hx.measurableSet,hx'⟩
    ⟨hb.measurableSet,hb'⟩ ⟨hp.measurableSet,hp'⟩]
  exact hn

end UniqueCFT.FixedArmLimit
end
