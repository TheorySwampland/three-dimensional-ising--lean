module

public import UniqueCFT.Model.Loop.GuardChannel
public import UniqueCFT.Model.Loop.ChannelScale
public import UniqueCFT.Lattice.Collar.Expand
public import UniqueCFT.Lattice.Collar.Side
import Mathlib.Tactic.Linarith

/-! The first partial side, the original four windows, and the four
punctured windows at an actual radial cut. Both sides are prepared
on the same set of admissible radii. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Band

open Entropy Entropy.Pulse Entropy.Sweep Entropy.Sweep.Curve GNS.Spectrum Set Metric Narrow
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {ξ : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p ξ μ)
    (hR : IsWightmanReconstruction μ R)
    {s r t η u ρ δ a Δ : ℝ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {B U V : Set ℂ}

structure Ready (M : Set ℂ → VonNeumannAlgebra H) (r t u a : ℝ) (B : Set ℂ) (ρ : ℝ) : Prop where
  channel : Opened M r t u a ρ
  side : ∀ i, Exact M (stage r t u B i ρ)

theorem Sector.ready_countable (g : Sector t u) (hs : IsScaleCovariant μ Δ)
    (ha : 0 < a) (hr : 2*a < r) (ho : IsOpen B) (hb : B ⊆ ball (0:ℂ) r)
    (hc : CurveCover (frontier B))
    (hi : ∀ k ∈ Ioo (0:ℝ) 1, ∀ z ∈ closure B, k • z ∈ B) :
    {ρ ∈ Ioo a (2*a) | ¬ Ready (planeNet (completedGround hμ hR).net) r t u a B ρ}.Countable := by
  have hx := g.channel_jump hμ hR ha hr
  have he (i : Bool) := GNS.countable_exact_scaled hμ hR hs (U := stage r t u B i)
    (f := fun ρ => r+ρ) (show a < 2*a by linarith only [ha])
    (fun _ h => by linarith only [hr,h.1,ha]) (fun _ _ => stage_open _ _ _ _ _ ho)
    (fun _ _ => stage_bound _ _ _ _ _ (isBounded_ball.subset hb))
    (fun _ _ => g.stage_curve _ _ _ (isBounded_ball.subset hb) hc)
    (fun _ h _ h' he _ hz => g.stage_dilate (ha.trans_le h.1) he (h'.2.trans_lt hr) hb hi hz)
  apply (hx.union ((he false).union (he true))).mono
  rintro ρ ⟨hρ,hn⟩
  by_contra hh
  apply hn
  refine ⟨by_contra fun h => hh (.inl ⟨hρ,h⟩),?_⟩
  intro i
  cases i
  · exact by_contra fun h => hh (.inr (.inl ⟨hρ,h⟩))
  exact by_contra fun h => hh (.inr (.inr ⟨hρ,h⟩))

theorem Radial.opening_dual {q : LineCut} (h : Radial q r t u ρ)
    (ha : 0 < a) (hρ : a < ρ) (hi : ball 0 (r-a/8) ⊆ q.B)
    (hw : Windows q.B q.U q.V)
    (hp : Opened (planeNet (completedGround hμ hR).net) r t u a ρ)
    (he : ExactUnions (planeNet (completedGround hμ hR).net) q.B q.U q.V) :
    Gate.OpeningDual (planeNet (completedGround hμ hR).net) q.gate.inner q.B q.U q.V := by
  have hc : q.gate.inner.hole = interior (hole r t u ρ) := congrArg interior h.central
  have hd := hp.2.unions hw hi
    ((hp.inside hρ (le_refl _) ha).trans hi) he
  have hf : CurveCover (frontier q.hole) := by rw [h.central]; exact hole_curve _ _ _ _
  refine ⟨h.wing_bound,?_,?_,?_,?_,he⟩
  · apply hf.mono
    rintro z ⟨hz,hn⟩
    have he' := (h.left hz).resolve_left (fun hh => hn (.inr hh))
    have ht : z ∈ closure (interior q.hole) := by_contra fun hh => hn (.inl ⟨he'.1,hh⟩)
    exact ⟨closure_mono interior_subset ht,fun hh => he'.2 (interior_subset hh)⟩
  · apply hf.mono
    rintro z ⟨hz,hn⟩
    have he' := (h.right hz).resolve_left (fun hh => hn (.inr hh))
    have ht : z ∈ closure (interior q.hole) := by_contra fun hh => hn (.inl ⟨he'.1,hh⟩)
    exact ⟨closure_mono interior_subset ht,fun hh => he'.2 (interior_subset hh)⟩
  · rw [hc]
    exact hp.1
  rw [Gate.openedBase,hc]
  exact hd

end UniqueCFT.Geometry.Collar.Band
end
