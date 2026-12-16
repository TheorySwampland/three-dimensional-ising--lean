module

public import UniqueCFT.Model.Loop.ChannelJump
public import UniqueCFT.Model.Loop.Puncture
import Mathlib.Tactic.Linarith

/-! One choice of the aperture opens every surrounding exact region
at once. The allowance of a countable exceptional set is independent
of the number of outer wings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Entropy Entropy.Pulse Entropy.Sweep Spectrum Set Metric Narrow Bornology
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def ChannelExact (M : Set ℂ → VonNeumannAlgebra H) (q : ℝ) (X : Set ℂ) : Prop :=
  ∀ D, IsOpen D → IsBounded D → ball (0:ℂ) q ⊆ D → Curve.Exact M D →
    Curve.Exact M (D \ closure (interior X))

variable {ν : CriticalState} {p : NormalizationTest} {ξ : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p ξ μ)
    (hR : IsWightmanReconstruction μ R) {X : ℝ → Set ℂ} {r a : ℝ}

theorem countable_channel (ha : 0 < a) (_hr : 2*a < r)
    (hx : ∀ ρ ∈ Icc a (2*a), X ρ ⊆ closedBall (0:ℂ) (r-a/2))
    (hc : ∀ ρ ∈ Icc a (2*a), CurveCover (frontier (X ρ)))
    (hm : ∀ ρ ∈ Icc a (2*a), ∀ σ ∈ Icc a (2*a), ρ < σ →
      closure (X σ) ⊆ interior (X ρ)) :
    {ρ ∈ Ioo a (2*a) | ¬ (Curve.Exact (planeNet (completedGround hμ hR).net) (interior (X ρ)) ∧
      ChannelExact (planeNet (completedGround hμ hR).net) (r-a/8) (X ρ))}.Countable := by
  have hi {t : ℝ} (ht : t ∈ Icc (-(2*a)) (-a)) : -t ∈ Icc a (2*a) :=
    ⟨by linarith only [ht.2],by linarith only [ht.1]⟩
  have ht := countable_exact hμ hR (U := fun t => interior (X (-t)))
    (show -(2*a) < -a by linarith only [ha]) (fun _ _ => isOpen_interior)
    (fun _ h => isBounded_closedBall.subset (interior_subset.trans (hx _ (hi h))))
    (fun _ h => (hc _ (hi h)).mono frontier_interior_subset)
    (fun s hs t ht h => (closure_mono interior_subset).trans
      (hm _ (hi ht) _ (hi hs) (neg_lt_neg h)))
  have hP := countable_exact hμ hR (U := fun ρ => ball (0:ℂ) (channelRadius r a ρ))
    (show a < 2*a by linarith only [ha]) (fun _ _ => isOpen_ball)
    (fun _ _ => isBounded_ball) (fun _ _ =>
      (CurveCover.sphere _ _).mono frontier_ball_subset_sphere)
    (fun s _ t _ h => closure_ball_subset_closedBall.trans
      (closedBall_subset_ball (by unfold channelRadius; linarith only [h])))
  have hJ := countable_channel_jump hμ hR (r := r) ha hc hm
  apply ((ht.image (fun t => -t)).union (hP.union hJ)).mono
  rintro ρ ⟨hρ,he⟩
  have hρ' := Ioo_subset_Icc_self hρ
  by_contra hn
  refine he ⟨?_,?_⟩
  · by_contra hh
    apply hn
    exact .inl ⟨-ρ,⟨⟨by linarith only [hρ.2],by linarith only [hρ.1]⟩,
      by simpa only [neg_neg] using hh⟩,neg_neg _⟩
  intro D ho hb hi' hd
  have hiD : ball (0:ℂ) (channelRadius r a ρ) ⊆ D :=
    (ball_subset_ball (by unfold channelRadius; linarith only [hρ.2,ha] :
      channelRadius r a ρ ≤ r-a/8)).trans hi'
  have hx' : closure (interior (X ρ)) ⊆ ball (0:ℂ) (channelRadius r a ρ) :=
    (closure_minimal (interior_subset.trans (hx _ hρ')) isClosed_closedBall).trans
      (closedBall_subset_ball (by unfold channelRadius; linarith only [hρ.1,ha]))
  exact exact_puncture hμ hR isOpen_ball ho isOpen_interior hb hiD hx'
    ((hc _ hρ').mono frontier_interior_subset)
    (by_contra fun h => hn (.inr (.inl ⟨hρ,h⟩))) hd
    (by_contra fun h => hn (.inr (.inr ⟨hρ,h⟩)))

theorem channel_raw {q : ℝ} {S D : Set ℂ}
    (h : ChannelExact (planeNet (completedGround hμ hR).net) q S)
    (hc : CurveCover (frontier S)) (ho : IsOpen D) (hb : IsBounded D) (hi : ball 0 q ⊆ D)
    (he : Curve.Exact (planeNet (completedGround hμ hR).net) D) :
    Curve.Exact (planeNet (completedGround hμ hR).net) (D \ closure S) := by
  apply exact_fill hμ hR (ho.sdiff isClosed_closure) (ho.sdiff isClosed_closure)
    (sdiff_subset_sdiff_right (closure_mono interior_subset)) (h D ho hb hi he)
  apply hc.mono
  exact fun _ hz => ⟨by_contra fun hh => hz.2 ⟨hz.1.1,hh⟩,
    fun hh => hz.1.2 (subset_closure hh)⟩

end UniqueCFT.GNS
end
