module

public import UniqueCFT.Model.Loop.MixedMovement
public import UniqueCFT.Model.Loop.AxialBridge
public import UniqueCFT.Lattice.Planar.Mixed.AxialCover
import Mathlib.Tactic.Linarith

/-! The physical inversion comparison in an axial window removes the
whole smaller patch. Combining the special and ordinary steps proves
mixed duality without a prescribed terminal duality or a global fee. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Planar Entropy.Planar.PlanePartition Entropy.Pulse GNS.Spectrum
open Entropy.Sweep.Inner.Saturation Entropy.PulseWord.Algebra Narrow Set Metric Filter
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {U W V E X : Set ℂ} {q e : ℂ} {l κ ρ : ℝ}
    {F : Finset ℂ}

theorem GNS.LocalPatch.mono (h : GNS.LocalPatch hμ hR U W E) (hx : X ⊆ E) :
    GNS.LocalPatch hμ hR U W X := by
  intro hn
  obtain ⟨hb,B,P,D,hp,hi,hj,hk,hb',hd,hf⟩ := h (hn.mono hx)
  exact ⟨hb.subset hx,B,P,D,hp,hi,hj,hx.trans hk,hb',hd,ne_top_of_le_ne_top hf
    (chargeAt_mono _ _ _ ((GNS.completed_local hμ hR).isotone hx))⟩

namespace FixedArmLimit

variable (h : FixedArmLimit hμ hR α t)
include h

theorem local_axial (hp : PlanePartition U W V)
    (hu : InwardCone U q l κ e) (hv : InwardCone V q l κ (-e))
    (hq : q ∈ closure U)
    (ha : AxialComparison (AtRadius ν t (GNS.unitContact hμ hR)) U W V q e l κ ρ) :
    GNS.LocalPatch hμ hR U W (V ∩ ball q ρ) := by
  obtain ⟨r,d,s,w,hr,hl,hd,hd',hk,hρ,hs,ht⟩ := ha
  exact h.axial_patch hp hu hv hq hr hl hd hd' hk hs (hp.right.inter isOpen_ball)
    (inter_subset_inter Subset.rfl (ball_subset_ball hρ)) ht

theorem local_first (hp : PlanePartition U W V) (hn : U.Nonempty)
    (hq : q ∈ closure U)
    (ha : MarkedChart (AtRadius ν t (GNS.unitContact hμ hR)) U W V q) :
    Cutoff.First (GNS.PatchMove hμ hR U W V) q := by
  obtain ⟨l,κ,e,hu,hv,hh⟩ := ha
  intro c hc ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp hc
  obtain ⟨l',hl,ρ,hρ,ha'⟩ := hh (min ε δ) (lt_min hε hδ)
  have hz : ∀ z ∈ ball q l', c.val z = 0 :=
    fun _ h => hd (ball_subset_ball ((hl.2.trans (min_le_left _ _)).trans (min_le_right _ _)) h)
  have hρ' : ρ < ε := ha'.support.trans_lt (by
    linarith only [hl.1,hl.2.trans ((min_le_left _ _).trans (min_le_left ε δ))])
  refine ⟨ρ,hρ,hρ',.of_forall fun b hg => ?_⟩
  obtain ⟨h₁,h₂⟩ := Cutoff.fresh_cones hp hn hu hv
    ⟨hl.1,hl.2.trans (min_le_right _ _)⟩ hz b
  exact (h.local_axial hg h₁ h₂ (closure_mono subset_union_left hq)
    (ha'.fresh hp hn hu.unit hz b)).mono (Cutoff.added_inside hp c hρ b)

theorem local_ordinary (hp : PlanePartition U W V) (hn : U.Nonempty)
    (hq : q ∈ closure U)
    (ha : OrdinaryChart (AtRadius ν t (GNS.unitContact hμ hR)) U W V q) :
    Cutoff.Ordinary (GNS.PatchMove hμ hR U W V) q := by
  obtain ⟨l,κ,e,hu,hv,hw,ρ,hρ,ht⟩ := ha
  refine ⟨ρ,hρ,fun c => ?_⟩
  filter_upwards [c.cones hp hn hu hv hw,ht c] with b hb hh hg
  exact (h.local_axial hg hb.1 hb.2 (closure_mono subset_union_left hq) hh).mono
    (Cutoff.added_inside hp c hρ b)

theorem mixed_axial_cover (hp : PlanePartition U W V)
    (hb : Bornology.IsBounded U ∨ Bornology.IsBounded V)
    (ha : AxialCover (AtRadius ν t (GNS.unitContact hμ hR)) U W V F) :
    GNS.mixed hμ hR U W = (GNS.mixed hμ hR V W).commutant := by
  rcases U.eq_empty_or_nonempty with he|hn
  · exact (GNS.mixed_separated hμ hR hp hb (by rw [he,closure_empty]; simp)).symm
  exact GNS.mixed_of_local_patches hμ hR hp hn hb ha.conical
    (fun q hq => h.local_first hp hn (ha.marks hq).1 (ha.first q hq))
    (fun q hq hq' => h.local_ordinary hp hn hq.1 (ha.other q hq hq'))

end FixedArmLimit
end UniqueCFT
end
