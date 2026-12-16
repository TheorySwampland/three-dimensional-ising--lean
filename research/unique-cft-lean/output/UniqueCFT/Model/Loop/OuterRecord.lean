module

public import UniqueCFT.Model.Loop.Outer
public import UniqueCFT.Model.Loop.MixedBuffer
public import UniqueCFT.Model.Loop.Diagonal
public import UniqueCFT.Lattice.Planar.Mixed.Partition
public import UniqueCFT.Entropy.Curve.MixedExact
public import UniqueCFT.Lattice.Curve.OuterAlgebra

/-! A separated classical record can be kept alongside a finite
family of contractible components throughout the approximation by
larger quantum regions. No regularity of the record beyond its curve
cover is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Set Filter Narrow Entropy Entropy.Sweep Entropy.Sweep.Curve Entropy.Pulse
open Entropy.Planar Entropy.PulseWord.Algebra GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {α : ℝ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}
    {A P : Set ℂ} {c : ℂ}

theorem FixedArmLimit.outer_algebra (h : FixedArmLimit hμ hR α t)
    (ho : IsOpen A) (hb : Bornology.IsBounded A) (hn : A.Nonempty) (hi : Inset A c) :
    OuterAlgebra (planeNet (completedGround hμ hR).net) A := by
  obtain ⟨_,hs⟩ := h.scale
  apply OuterAlgebra.of_motion ho hb hn (GNS.completed_local hμ hR)
    (GNS.completed_local_split hμ hR) (GNS.contraction_limit hR hs c)
  filter_upwards [hi,(eventually_gt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono
    nhdsWithin_le_nhds] with s ht hp
  have hv : IsOpen ((fun z : ℂ => s • z - (s-1) • c) ⁻¹' A) := ho.preimage (by fun_prop)
  exact ⟨_,hv,ht,(GNS.contraction_on_open hμ hR hs c hp ho).le⟩

namespace GNS

theorem outer_record (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R)
    (h : OuterAlgebra (planeNet (completedGround hμ hR).net) A)
    (hp : IsOpen P) (ca : CurveCover (frontier A)) (cp : CurveCover (frontier P))
    (hd : Disjoint (closure A) (closure P)) :
    MixedExact (planeNet (completedGround hμ hR).net) (diagonal hμ hR) A P := by
  have h₀ := PlanePartition.standard h.opened hp ca cp
    (hd.mono subset_closure subset_closure)
  unfold MixedExact
  apply h.remove (diagonal_le hμ hR hp cp) hd
  intro W hw _ hi
  have hs : closure A ⊆ W ∩ (closure P)ᶜ :=
    subset_inter hi (disjoint_left.mp hd)
  obtain ⟨u,hu,hk⟩ := Patch.covers_compact (hw.inter isClosed_closure.isOpen_compl)
    (h.inhabited.mono (subset_closure.trans hs)) hs h.bounded.isCompact_closure
  have hd' : Disjoint u.core P :=
    disjoint_left.mpr fun _ hz he => (hu (subset_closure (u.inside hz))).2 (subset_closure he)
  have h₁ := PlanePartition.standard u.open_core hp u.core_cover cp hd'
  have hv : Disjoint (closure A) (closure (closure (u.core ∪ P))ᶜ) := by
    have hx : closure (closure (u.core ∪ P))ᶜ ⊆ u.coreᶜ :=
      closure_minimal (compl_subset_compl.mpr (subset_union_left.trans subset_closure))
        u.open_core.isClosed_compl
    exact disjoint_left.mpr fun _ ha hb => hx hb (hk ha)
  have ha := subset_closure.trans hk
  have he := mixed_buffer hμ hR h₀ h₁ (.inl h.bounded) ha
    (compl_subset_compl.mpr (closure_mono (union_subset_union ha Subset.rfl))) hv
  exact he.trans (join_mono ((completed_local hμ hR).isotone
    (fun _ hz => (hu (subset_closure (u.inside hz))).1)) le_rfl)

end GNS

namespace Entropy.Sweep.Curve.Gate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {g : Gate}

theorem Cuts.joint_outer (h : g.Cuts P) (hs : CurveCover g.seam)
    (hm : PlanarLocal M) (hc : CircleCover M 1)
    (hw : ∀ k < g.count, Windows (g.base k) (g.piece false k) (g.piece true k))
    (he : ∀ k < g.count, OuterAlgebra M (g.base k))
    (hn : 0 < g.count) : OuterAlgebra M g.joint := by
  suffices ∀ n ≤ g.count, 0 < n → OuterAlgebra M (collect g.base n) from this _ le_rfl hn
  intro n hl hp
  induction n with
  | zero => exact (Nat.lt_irrefl 0 hp).elim
  | succ n ih =>
    have heq : collect g.base (n+1) = g.base n ∪ collect g.base n := by
      have heq' (k : ℕ) : collect g.base k = ⋃ j ∈ Finset.range k, g.base j := by simp [collect]
      rw [heq',heq',Finset.range_add_one,Finset.set_biUnion_insert]
    rw [heq]
    rcases Nat.eq_zero_or_pos n with hz|hn'
    · subst n
      simpa [collect] using he 0 hl
    exact (he n hl).union (ih (Nat.le_of_succ_le hl) hn') hm hc
      ((h.group_gap hs hw n hl).mono
        (closure_mono (subset_union_left.trans subset_union_left))
        (closure_mono (subset_union_left.trans subset_union_left)))

end Entropy.Sweep.Curve.Gate
end UniqueCFT
end
