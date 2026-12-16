module

public import UniqueCFT.Lattice.Loop.Splice.Inward.Slot
public import UniqueCFT.Model.Loop.ChannelUnion
import UniqueCFT.Lattice.Planar.SeamLimit
import Mathlib.Tactic.Linarith

/-! Moving the primary slot at a disk centered below the contact.
Three nested families suffice for the aperture selection, independently
of the external windows and of their truncation length. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track

open Anchor Set Metric Narrow Pulse GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p₀ : NormalizationTest} {μ : FieldLaw}
    {ξ : ℕ → ℝ} {R : WightmanFamily 2}
    (p : Track) (hμ : IsSubsequentialScalingLimit ν p₀ ξ μ) (hR : IsWightmanReconstruction μ R)
    {a : ℝ}

def shell (a ρ : ℝ) := ball (pole p.r) (GNS.channelRadius p.r a ρ)

def channel (a ρ : ℝ) := p.shell a ρ \ closure (interior (p.slotArea ρ))

def Prepared {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : Set ℂ → VonNeumannAlgebra H) (a ρ : ℝ) : Prop :=
  Curve.Exact M (interior (p.slotArea ρ)) ∧ Curve.Exact M (p.shell a ρ) ∧
    Curve.Exact M (p.channel a ρ)

theorem countable_prepared (ha : 0 < a) (_hl : 4*a < p.r) :
    {ρ ∈ Ioo a (2*a) | ¬ p.Prepared (planeNet (completedGround hμ hR).net) a ρ}.Countable := by
  have ha' : a < 2*a := by linarith only [ha]
  have ht := GNS.countable_exact hμ hR (U := fun t => interior (p.slotArea (-t)))
    (show -(2*a) < -a by linarith only [ha]) (fun _ _ => isOpen_interior)
    (fun _ _ => isBounded_closedBall.subset (interior_subset.trans sdiff_subset))
    (fun _ _ => (p.slot_curve _).mono frontier_interior_subset)
    (fun _ _ _ _ h => (closure_mono interior_subset).trans (p.slot_strict (neg_lt_neg h)))
  have ho (ρ : ℝ) : IsOpen (p.shell a ρ) := isOpen_ball
  have hb (ρ : ℝ) : Bornology.IsBounded (p.shell a ρ) := isBounded_ball
  have hc (ρ : ℝ) : CurveCover (frontier (p.shell a ρ)) :=
    (CurveCover.sphere _ _).mono frontier_ball_subset_sphere
  have hm {ρ σ : ℝ} (hlt : ρ < σ) : closure (p.shell a ρ) ⊆ p.shell a σ :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (by
      unfold GNS.channelRadius
      linarith only [hlt]))
  have hs := GNS.countable_exact hμ hR ha' (U := p.shell a)
    (fun _ _ => ho _) (fun _ _ => hb _) (fun _ _ => hc _) (fun _ _ _ _ h => hm h)
  have hj := GNS.countable_exact hμ hR ha' (U := p.channel a)
    (fun _ _ => (ho _).sdiff isClosed_closure) (fun _ _ => (hb _).subset sdiff_subset)
    (fun _ _ => (hc _).frontier_diff
      ((p.slot_curve _).mono (frontier_closure_subset.trans frontier_interior_subset)))
    (fun ρ _ σ _ h => by
      have he : closure (p.channel a ρ) ⊆ (interior (p.slotArea ρ))ᶜ :=
        closure_minimal (fun _ hz hi => hz.2 (subset_closure hi)) isOpen_interior.isClosed_compl
      intro z hz
      exact ⟨hm h (closure_mono sdiff_subset hz),fun hx =>
        he hz (p.slot_strict h (closure_mono interior_subset hx))⟩)
  apply ((ht.image (fun t => -t)).union (hs.union hj)).mono
  rintro ρ ⟨hρ,hn⟩
  by_contra he
  apply hn
  refine ⟨by_contra fun h => he (.inl ?_),by_contra fun h => he (.inr (.inl ⟨hρ,h⟩)),
    by_contra fun h => he (.inr (.inr ⟨hρ,h⟩))⟩
  exact ⟨-ρ,⟨⟨by linarith only [hρ.2],by linarith only [hρ.1]⟩,
    by simpa only [neg_neg] using h⟩,neg_neg _⟩

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track
end
