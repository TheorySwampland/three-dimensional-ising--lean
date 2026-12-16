module

public import UniqueCFT.Lattice.Curve.Outer
public import UniqueCFT.Model.PlaneSplit
public import UniqueCFT.Model.Loop.Contract
public import UniqueCFT.Model.Loop.Fill
public import UniqueCFT.Model.Loop.Group

/-! The plane of the actual field limit is outer regular on finite
separated unions of contractible windows, with rectifiable seams
removed if needed. Each component has its own contraction center. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Sweep Entropy.Sweep.Curve Entropy.Pulse GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Set Filter
open scoped Topology

namespace Entropy.Sweep.Curve

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {B U V A X Y : Set ℂ}

structure RegularUnions (M : Set ℂ → VonNeumannAlgebra H) (B U V : Set ℂ) : Prop where
  base : OuterRegular M B
  left : OuterRegular M (B ∪ U)
  right : OuterRegular M (B ∪ V)
  full : OuterRegular M (B ∪ U ∪ V)

theorem RegularUnions.merge (h : RegularUnions M B U V) (k : RegularUnions M A X Y)
    (hm : Monotone M) (hd : Disjoint (closure (B ∪ U ∪ V)) (closure (A ∪ X ∪ Y))) :
    RegularUnions M (B ∪ A) (U ∪ X) (V ∪ Y) := by
  have hb : B ⊆ B ∪ U ∪ V := subset_union_left.trans subset_union_left
  have ha : A ⊆ A ∪ X ∪ Y := subset_union_left.trans subset_union_left
  have hv : B ∪ V ⊆ B ∪ U ∪ V := union_subset_union subset_union_left Subset.rfl
  have hy : A ∪ Y ⊆ A ∪ X ∪ Y := union_subset_union subset_union_left Subset.rfl
  have he (C D E F : Set ℂ) : C ∪ D ∪ (E ∪ F) = C ∪ E ∪ (D ∪ F) := by
    rw [union_assoc,union_assoc,union_left_comm D E]
  constructor
  · exact h.base.union k.base hm (hd.mono (closure_mono hb) (closure_mono ha))
  · rw [he]
    exact h.left.union k.left hm (hd.mono (closure_mono subset_union_left)
      (closure_mono subset_union_left))
  · rw [he]
    exact h.right.union k.right hm (hd.mono (closure_mono hv) (closure_mono hy))
  rw [he B A,he]
  exact h.full.union k.full hm hd

theorem Gate.Cuts.collected_regular {g : Gate} {P : Set ℂ} {n : ℕ}
    (h : g.Cuts P) (hs : Narrow.CurveCover g.seam) (hm : Monotone M)
    (hw : ∀ k < g.count, Windows (g.base k) (g.piece false k) (g.piece true k))
    (he : ∀ k < g.count, RegularUnions M (g.base k) (g.piece false k) (g.piece true k))
    (hn : n ≤ g.count) (hp : 0 < n) :
    RegularUnions M (collect g.base n) (collect (g.piece false) n) (collect (g.piece true) n) := by
  have next (F : ℕ → Set ℂ) (i : ℕ) : collect F (i+1) = F i ∪ collect F i := by
    have he (k : ℕ) : collect F k = ⋃ j ∈ Finset.range k, F j := by simp [collect]
    rw [he,he,Finset.range_add_one,Finset.set_biUnion_insert]
  induction n with
  | zero => exact (Nat.lt_irrefl 0 hp).elim
  | succ n ih =>
    simp only [next]
    rcases Nat.eq_zero_or_pos n with hn' | hp'
    · subst n
      simpa [collect] using he 0 hn
    exact (he n hn).merge (ih (Nat.le_of_succ_le hn) hp') hm (h.group_gap hs hw n hn)

end Entropy.Sweep.Curve

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {A B U V P : Set ℂ} {c : ℂ} {g : Gate}

theorem GNS.outer_exact
    (h : OuterRegular (planeNet (completedGround hμ hR).net) A) :
    Exact (planeNet (completedGround hμ hR).net) A := by
  unfold Exact
  rw [← union_empty A] -- the extra window is empty
  rw [union_empty A]
  have ht := h.remove (T := (planeNet (completedGround hμ hR).net (closure A)ᶜ).commutant)
    isOpen_empty Bornology.isBounded_empty (by simp)
    (fun W hw hi => by
      rw [union_empty]
      exact completed_buffer hμ hR h.bounded hw (h.inhabited.mono (subset_closure.trans hi)) hi)
  rwa [union_empty] at ht

theorem GNS.outer_fill (h : OuterRegular (planeNet (completedGround hμ hR).net) B)
    (ho : IsOpen A) (hi : A ⊆ B) (hs : Narrow.CurveCover (B \ A)) :
    OuterRegular (planeNet (completedGround hμ hR).net) A :=
  h.of_fill (completed_local hμ hR) (completed_cover hμ hR 1) ho hi hs
    (curve_fill hμ hR ho h.opened hi hs)

theorem GNS.regular_exact
    (h : RegularUnions (planeNet (completedGround hμ hR).net) B U V) :
    ExactUnions (planeNet (completedGround hμ hR).net) B U V :=
  ⟨outer_exact h.base,outer_exact h.left,outer_exact h.right,outer_exact h.full⟩

theorem GNS.gate_exact (hg : g.Cuts P) (hs : Narrow.CurveCover g.seam)
    (hw : ∀ k < g.count, Windows (g.base k) (g.piece false k) (g.piece true k))
    (he : ∀ k < g.count, RegularUnions (planeNet (completedGround hμ hR).net)
      (g.base k) (g.piece false k) (g.piece true k)) :
    (∀ k < g.count, ExactUnions (planeNet (completedGround hμ hR).net)
      (g.base k) (g.piece false k) (g.piece true k)) ∧
    (∀ k < g.count, 0 < k → ExactUnions (planeNet (completedGround hμ hR).net)
      (collect g.base k) (collect (g.piece false) k) (collect (g.piece true) k)) :=
  ⟨fun k hk => regular_exact (he k hk),fun _ hk hp => regular_exact
    (hg.collected_regular hs (completed_local hμ hR).isotone hw he hk.le hp)⟩

namespace FixedArmLimit

variable (h : FixedArmLimit hμ hR α t)
include h

theorem outer_inset (ho : IsOpen B) (hb : Bornology.IsBounded B)
    (hn : B.Nonempty) (hi : Inset B c) :
    OuterRegular (planeNet (completedGround hμ hR).net) B := by
  obtain ⟨_,hs⟩ := h.scale
  apply OuterRegular.of_motion ho hb hn (GNS.completed_local hμ hR)
    (GNS.completed_cover hμ hR 1) (GNS.completed_local_split hμ hR)
    (GNS.contraction_limit hR hs c)
  filter_upwards [hi,(eventually_gt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono
    nhdsWithin_le_nhds] with s ht hp
  have hv : IsOpen ((fun z : ℂ => s • z - (s-1) • c) ⁻¹' B) := ho.preimage (by fun_prop)
  exact ⟨_,hv,ht,(GNS.contraction_on_open hμ hR hs c hp ho).le⟩

theorem group_regular (hg : g.Cuts P) (hs : Narrow.CurveCover g.seam)
    (hw : ∀ k < g.count, Windows (g.base k) (g.piece false k) (g.piece true k))
    (ht : ∀ k < g.count, Transfers (planeEntropy ν) (Real.exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) (g.base k) (g.piece false k) (g.piece true k))
    (he : ∀ k < g.count, RegularUnions (planeNet (completedGround hμ hR).net)
      (g.base k) (g.piece false k) (g.piece true k)) :
    Transfers (planeEntropy ν) (Real.exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) g.joint (g.ends false) (g.ends true) :=
  h.group_transfer hg hs hw ht (fun k hk _ => GNS.regular_exact (he k hk))
    (fun _ hk hp => GNS.regular_exact (hg.collected_regular hs
      (GNS.completed_local hμ hR).isotone hw he hk.le hp))

end FixedArmLimit
end UniqueCFT
end
