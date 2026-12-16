module

public import UniqueCFT.Model.Loop.Splice.Channel
public import UniqueCFT.Model.Loop.MixedMotion
public import UniqueCFT.Lattice.Loop.Splice.Inward.Plan
import Mathlib.Tactic.Linarith

/-! The hole opposite the inward contact has one tangent pad. Its
normal frame reduces it to a single decreasing family, so one
countable exceptional set works for every position and angle. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Pulse Entropy.Sweep GNS.Spectrum Geometry.Wedge Set Metric Curve
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

namespace Entropy.Sweep.Splice.Inward

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {r ρ σ : ℝ}

def slot (r ρ : ℝ) := closedBall (0:ℂ) (r-ρ) \ pad r ρ false

theorem slot_strict (hs : ρ < σ) :
    closure (slot r σ) ⊆ interior (slot r ρ) := by
  let A := ball (0:ℂ) (r-ρ) \ closedBall (station r ρ false) ρ
  have ho : IsOpen A := isOpen_ball.sdiff isClosed_closedBall
  have hi : A ⊆ slot r ρ := sdiff_subset_sdiff ball_subset_closedBall ball_subset_closedBall
  apply Subset.trans _ (interior_maximal hi ho)
  have hx : closure (slot r σ) ⊆ closedBall (0:ℂ) (r-σ) :=
    closure_minimal sdiff_subset isClosed_closedBall
  have hh : closure (slot r σ) ⊆ (pad r σ false)ᶜ :=
    closure_minimal (fun _ hz => hz.2) isOpen_ball.isClosed_compl
  intro z hz
  have hn := mem_closedBall_zero_iff.mp (hx hz)
  exact ⟨(hx.trans (closedBall_subset_ball (by linarith only [hs]))) hz,
    fun he => hh hz (pad_larger hs hn he)⟩

def Prepared (M : Set ℂ → VonNeumannAlgebra H) (r c ρ : ℝ) : Prop :=
  Exact M (interior (slot r ρ)) ∧ GNS.ChannelExact M (r-c/8) (slot r ρ)

end Entropy.Sweep.Splice.Inward

namespace GNS

open Entropy.Sweep.Splice.Inward
variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a : ℕ → ℝ} {R : WightmanFamily 2} {r c : ℝ}

theorem countable_inward (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) (hc : 0 < c) (hl : 4*c < r) :
    {ρ ∈ Ioo c (2*c) | ¬ Prepared (planeNet (completedGround hμ hR).net) r c ρ}.Countable := by
  apply countable_channel hμ hR (X := slot r) hc (by linarith only [hc,hl])
  · intro ρ hρ
    exact sdiff_subset.trans (closedBall_subset_closedBall (by linarith only [hρ.1,hc]))
  · exact fun ρ _ => ((Narrow.CurveCover.sphere _ _).mono frontier_closedBall_subset_sphere).frontier_diff
      (Splice.pad_curve r ρ false).1
  exact fun _ _ _ _ hs => slot_strict hs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {A X D : Set ℂ} {f : ℂ ≃ₜ ℂ}
    {u : Motion H} {q : ℝ}

theorem frame_exact_iff
    (he : ∀ A : Set ℂ, IsOpen A → M (f ⁻¹' A) = conjugate u (M A)) (ho : IsOpen A) :
    Exact M (f ⁻¹' A) ↔ Exact M A := by
  rw [Exact,Exact,← f.preimage_closure,← preimage_compl,
    he _ isClosed_closure.isOpen_compl,he _ ho,conjugate_commutant]
  refine ⟨fun h => ?_,conjugate_mono _⟩
  simpa only [conjugate_inv] using conjugate_mono u⁻¹ h

theorem ChannelExact.frame (h : ChannelExact M q X)
    (hi : Isometry f) (he : ∀ A : Set ℂ, IsOpen A → M (f ⁻¹' A) = conjugate u (M A))
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (hs : f ⁻¹' ball 0 q ⊆ D) (hd : Exact M D) :
    Exact M (D \ closure (interior (f ⁻¹' X))) := by
  have ha := f.isOpenMap _ ho
  have ht : ball 0 q ⊆ f '' D := by
    intro z hz
    exact ⟨f.symm z,hs (by rwa [mem_preimage,f.apply_symm_apply]),f.apply_symm_apply _⟩
  have hx : Exact M (f '' D) := (frame_exact_iff he ha).mp (by
    rwa [preimage_image_eq _ f.injective])
  have ha' := h _ ha (hi.lipschitzWith.isBounded_image hb) ht hx
  have hh := (frame_exact_iff he (ha.sdiff isClosed_closure)).mpr ha'
  rwa [preimage_sdiff,preimage_image_eq _ f.injective,f.preimage_closure,
    f.preimage_interior] at hh

end GNS
end UniqueCFT
end
