module

public import UniqueCFT.Model.Loop.RegularRadius
public import UniqueCFT.Lattice.Curve.AxialComparison

/-! Exactness from static local geometry on the free interface.
The finitely many exceptional points may instead use a dedicated
first-move argument. All ordinary points share one subsequence of the
original scaling limit, including the points of perturbed interfaces. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Planar Entropy.Planar.PlanePartition Entropy.Pulse GNS.Spectrum
open Entropy.Sweep Entropy.Sweep.Inner.Saturation Narrow Set Metric Filter
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {U W V : Set ℂ} {q : ℂ} {F : Finset ℂ} {allowed : ℝ → Prop}

theorem Entropy.Sweep.Curve.SpecialPoint.marked (hs : Curve.SpecialPoint U W V q)
    (hp : PlanePartition U W V) (hq : q ∈ closure U ∩ closure V)
    (ha : ∃ᶠ r in 𝓝[>] (0:ℝ), allowed r) :
    MarkedChart allowed U W V q := by
  obtain ⟨l,κ,e,hu,hv,hh⟩ := hs.data hp hq
  refine ⟨l,κ,e,hu,hv,?_⟩
  intro ε hε
  obtain ⟨l',hl,ρ,hρ,_,_,⟨g⟩,hd⟩ := hh ε hε
  exact ⟨l',hl,ρ,hρ,hd.comparison g ha⟩

theorem Entropy.Sweep.Curve.RegularPoint.ordinary (hr : Curve.RegularPoint U V q)
    (hp : PlanePartition U W V) (hn : U.Nonempty)
    (hb : Bornology.IsBounded U ∨ Bornology.IsBounded V) (hc : Conical U V)
    (hq : q ∈ closure U ∩ closure V) (ha : ∃ᶠ r in 𝓝[>] (0:ℝ), allowed r) :
    OrdinaryChart allowed U W V q := by
  obtain ⟨l,κ,e,hu,hv,hw,ρ,hρ,_,_,⟨g⟩,hs⟩ := hr.data hp hn hb hc hq
  exact ⟨l,κ,e,hu,hv,hw,ρ,hρ,fun c => (hs c).mono fun _ hd => hd.comparison g ha⟩

namespace FixedArmLimit

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} (h : FixedArmLimit hμ hR α t)

include h

theorem mixed_with_special (hα : 0 < α) (hp : PlanePartition U W V)
    (hb : Bornology.IsBounded U ∨ Bornology.IsBounded V) (hi : Conical U V)
    (hm : (F : Set ℂ) ⊆ closure U ∩ closure V)
    (hs : ∀ q ∈ F, Curve.SpecialPoint U W V q ∨ Cutoff.First (GNS.PatchMove hμ hR U W V) q)
    (ho : ∀ q ∈ closure U ∩ closure V, q ∉ F → Curve.RegularPoint U V q) :
    GNS.mixed hμ hR U W = (GNS.mixed hμ hR V W).commutant := by
  rcases U.eq_empty_or_nonempty with he|hn
  · exact (GNS.mixed_separated hμ hR hp hb (by rw [he,closure_empty]; simp)).symm
  obtain ⟨φ,hφ,hg⟩ := h.frequent_subsequence hα
  have hv := h.subsequence hφ
  apply GNS.mixed_of_local_patches hμ hR (F := F) hp hn hb hi
  · intro q hq
    rcases hs q hq with hh|hh
    · exact hv.local_first hp hn (hm hq).1 (hh.marked hp (hm hq) hg)
    exact hh
  intro q hq hq'
  exact hv.local_ordinary hp hn hq.1 ((ho q hq hq').ordinary hp hn hb hi hq hg)

theorem mixed_interface (hα : 0 < α) (hp : PlanePartition U W V)
    (hb : Bornology.IsBounded U ∨ Bornology.IsBounded V)
    (hi : Curve.RegularInterface U W V F) :
    GNS.mixed hμ hR U W = (GNS.mixed hμ hR V W).commutant :=
  h.mixed_with_special hα hp hb hi.conical hi.marks
    (fun q hq => .inl (hi.special q hq)) hi.regular

theorem measured_interface (hα : 0 < α) (hu : IsOpen U) (hw : IsOpen W)
    (cu : CurveCover (frontier U)) (cw : CurveCover (frontier W)) (hd : Disjoint U W)
    (hb : Bornology.IsBounded U ∨ Bornology.IsBounded (closure (U ∪ W))ᶜ)
    (hi : Curve.RegularInterface U W (closure (U ∪ W))ᶜ F) :
    Curve.MixedExact (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) U W :=
  (h.mixed_interface hα (PlanePartition.standard hu hw cu cw hd) hb hi).symm.le

end FixedArmLimit
end UniqueCFT
end
