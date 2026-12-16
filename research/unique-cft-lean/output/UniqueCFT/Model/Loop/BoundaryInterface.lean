module

public import UniqueCFT.Model.Loop.BoundaryPatch
public import UniqueCFT.Model.Loop.Interface

/-! Static physical duality with both ordinary vertices and straight
classical edges. Local data at finitely many marks suffice in addition
to the rolling ball condition on the remaining free arcs. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Entropy Entropy.Planar Entropy.Planar.PlanePartition Entropy.Pulse GNS.Spectrum
open Entropy.Sweep Narrow Set
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {U W V : Set ℂ} {F : Finset ℂ}
    (h : FixedArmLimit hμ hR α t)

include h

theorem mixed_with_boundary (hα : 0 < α) (hp : PlanePartition U W V)
    (hb : Bornology.IsBounded U ∨ Bornology.IsBounded V) (hi : Conical U V)
    (hm : (F : Set ℂ) ⊆ closure U ∩ closure V)
    (hs : ∀ q ∈ F, Curve.SpecialPoint U W V q ∨ Curve.BoundaryPoint U W V q)
    (ho : ∀ q ∈ closure U ∩ closure V, q ∉ F → Curve.RegularPoint U V q) :
    GNS.mixed hμ hR U W = (GNS.mixed hμ hR V W).commutant := by
  rcases U.eq_empty_or_nonempty with he|hn
  · exact (GNS.mixed_separated hμ hR hp hb (by rw [he,closure_empty]; simp)).symm
  obtain ⟨φ,hφ,hg⟩ := h.frequent_subsequence hα
  apply h.mixed_with_special hα hp hb hi hm _ ho
  intro q hq
  exact (hs q hq).imp_right fun hh => (h.subsequence hφ).local_boundary hp hn (hm hq) hh hg

theorem measured_with_boundary (hα : 0 < α) (hu : IsOpen U) (hw : IsOpen W)
    (cu : CurveCover (frontier U)) (cw : CurveCover (frontier W)) (hd : Disjoint U W)
    (hb : Bornology.IsBounded U ∨ Bornology.IsBounded (closure (U ∪ W))ᶜ)
    (hi : Conical U (closure (U ∪ W))ᶜ)
    (hm : (F : Set ℂ) ⊆ closure U ∩ closure (closure (U ∪ W))ᶜ)
    (hs : ∀ q ∈ F, Curve.SpecialPoint U W (closure (U ∪ W))ᶜ q ∨
      Curve.BoundaryPoint U W (closure (U ∪ W))ᶜ q)
    (ho : ∀ q ∈ closure U ∩ closure (closure (U ∪ W))ᶜ, q ∉ F →
      Curve.RegularPoint U (closure (U ∪ W))ᶜ q) :
    Curve.MixedExact (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) U W :=
  (h.mixed_with_boundary hα (PlanePartition.standard hu hw cu cw hd) hb hi hm hs ho).symm.le

end UniqueCFT.FixedArmLimit
end
