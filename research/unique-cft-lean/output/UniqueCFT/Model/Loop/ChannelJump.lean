module

public import UniqueCFT.Model.Loop.MixedJump
public import UniqueCFT.Model.Loop.Diagonal
public import UniqueCFT.Model.Loop.Fill
public import UniqueCFT.Lattice.Planar.Mixed.Partition
public import UniqueCFT.Lattice.Narrow.Separator
import Mathlib.Tactic.Linarith

/-! Give the opening radius a free interval. The hole shrinks and a
surrounding intermediate disk expands, so the punctured intermediate
domains form a strictly buffered family. The exceptional parameters
are countable. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Entropy Entropy.Planar Entropy.Pulse Entropy.Sweep Spectrum Set Metric Narrow Bornology
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {ξ : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p ξ μ)
    (hR : IsWightmanReconstruction μ R) {U X : ℝ → Set ℂ} {l r a : ℝ}

theorem countable_exact (hlr : l < r)
    (ho : ∀ t ∈ Icc l r, IsOpen (U t))
    (hb : ∀ t ∈ Icc l r, IsBounded (U t))
    (hc : ∀ t ∈ Icc l r, CurveCover (frontier (U t)))
    (hm : ∀ s ∈ Icc l r, ∀ t ∈ Icc l r, s < t → closure (U s) ⊆ U t) :
    {s ∈ Ioo l r | ¬ Curve.Exact (planeNet (completedGround hμ hR).net) (U s)}.Countable := by
  have hp (t : ℝ) (ht : t ∈ Icc l r) : PlanePartition (U t) ∅ (closure (U t))ᶜ := by
    simpa only [union_empty] using PlanePartition.standard (ho t ht) isOpen_empty (hc t ht)
      (by rw [frontier_empty]; exact CurveCover.empty) disjoint_bot_right
  apply (countable_mixed_exception hμ hR hlr hp ?_).mono
  · rintro s ⟨hs,he⟩
    refine ⟨hs,fun hh => he ?_⟩
    simp only [mixed,join_diagonal_empty] at hh
    exact hh.le
  intro s hs t ht hst
  have hi := hm s hs t ht hst
  have hi' := subset_closure.trans hi
  have hv : closure (closure (U t))ᶜ ⊆ (U t)ᶜ :=
    closure_minimal (compl_subset_compl.mpr subset_closure) (ho t ht).isClosed_compl
  exact ⟨.inl (hb s hs),hi',compl_subset_compl.mpr (closure_mono hi'),
    disjoint_left.mpr fun _ h h' => hv h' (hi h)⟩

def channelRadius (r a ρ : ℝ) := r-3*a/8+ρ/16

def channel (r a : ℝ) (X : ℝ → Set ℂ) (ρ : ℝ) :=
  ball (0:ℂ) (channelRadius r a ρ) \ closure (interior (X ρ))

theorem countable_channel_jump (ha : 0 < a)
    (hc : ∀ ρ ∈ Icc a (2*a), CurveCover (frontier (X ρ)))
    (hm : ∀ ρ ∈ Icc a (2*a), ∀ σ ∈ Icc a (2*a), ρ < σ →
      closure (X σ) ⊆ interior (X ρ)) :
    {ρ ∈ Ioo a (2*a) | ¬ Curve.Exact (planeNet (completedGround hμ hR).net)
      (channel r a X ρ)}.Countable := by
  apply countable_exact hμ hR (by linarith only [ha])
    (fun _ _ => isOpen_ball.sdiff isClosed_closure)
    (fun _ _ => isBounded_ball.subset sdiff_subset)
  · exact fun ρ hρ => ((CurveCover.sphere _ _).mono frontier_ball_subset_sphere).frontier_diff
      ((hc _ hρ).mono (frontier_closure_subset.trans frontier_interior_subset))
  intro ρ hρ σ hσ hlt
  have hi : closure (channel r a X ρ) ⊆ closedBall (0:ℂ) (channelRadius r a ρ) :=
    (closure_mono sdiff_subset).trans closure_ball_subset_closedBall
  have ho : closure (channel r a X ρ) ⊆ (interior (X ρ))ᶜ :=
    closure_minimal (fun _ hz hh => hz.2 (subset_closure hh)) isOpen_interior.isClosed_compl
  intro z hz
  exact ⟨(mem_closedBall.mp (hi hz)).trans_lt
    (by unfold channelRadius; linarith only [hlt]),fun h => ho hz
      (hm ρ hρ σ hσ hlt (closure_mono interior_subset h))⟩

end UniqueCFT.GNS
end
