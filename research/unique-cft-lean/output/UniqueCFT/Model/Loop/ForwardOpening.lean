module

public import UniqueCFT.Model.Loop.ForwardCorners
public import UniqueCFT.Model.Loop.ChannelUnion
public import UniqueCFT.Model.Loop.ChannelScale
public import UniqueCFT.Lattice.Roll.ForwardSide
import Mathlib.Tactic.Linarith

/-! Opening the disk in its two radial directions. A countable
exceptional set of apertures is independent of the two original
wings. It controls the channel, its complement in every exact
surrounding region, and the first side of the opening. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Set Metric Real Entropy Entropy.Sweep Entropy.Pulse GNS.Spectrum Geometry.Roll
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

namespace Geometry.Roll.Twin

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure Prepared (M : Set ℂ → VonNeumannAlgebra H) (η c ρ : ℝ) : Prop where
  gap : Curve.Exact M (interior (hole η ρ))
  channel : GNS.ChannelExact M (1-c/8) (hole η ρ)
  side : Curve.Exact M (halfDisk η ρ)

end Geometry.Roll.Twin

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {α Δ : ℝ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}
    {η c ρ : ℝ} {U V : Set ℂ}

namespace GNS

theorem countable_prepared (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) (hs : IsScaleCovariant μ Δ)
    (hη : |η| ≤ 1/8) (hc : 0 < c) (ht : 2*c ≤ 1/32) :
    {ρ ∈ Ioo c (2*c) | ¬ Twin.Prepared (planeNet (completedGround hμ hR).net) η c ρ}.Countable := by
  have hr {ρ : ℝ} (hρ : ρ ∈ Icc c (2*c)) : ρ ∈ Ioc 0 (1/32) :=
    ⟨hc.trans_le hρ.1,hρ.2.trans ht⟩
  have hh := countable_channel hμ hR (r := 1) (X := Twin.hole η)
    hc (by linarith only [ht]) (fun _ h => Twin.hole_bound h.1)
    (fun _ _ => Twin.hole_curve _ _) (fun _ _ _ h => Twin.hole_strict η (hr h).1)
  have hb := countable_exact_scaled hμ hR hs (U := Twin.halfDisk η) (f := Twin.zoom)
    (show c < 2*c by linarith only [hc])
    (fun _ h => Twin.zoom_pos (hr h).1) (fun _ _ => Twin.half_open _ _)
    (fun _ h => isBounded_ball.subset (Twin.half_inside (hr h)))
    (fun _ _ => Twin.half_curve hη _)
    (fun _ h _ k hl _ hz => Twin.half_strict hη (hr h).1 (hr k) hl hz)
  apply (hh.union hb).mono
  rintro ρ ⟨hρ,hn⟩
  by_cases he : Curve.Exact (planeNet (completedGround hμ hR).net) (Twin.halfDisk η ρ)
  · exact Or.inl ⟨hρ,fun hv => hn ⟨hv.1,hv.2,he⟩⟩
  exact Or.inr ⟨hρ,he⟩

end GNS

namespace Geometry.Roll.Twin

theorem opening_dual (q : Twin η ρ U V) (hc : 0 < c) (hu : IsOpen U) (hv : IsOpen V)
    (hp : Prepared (planeNet (completedGround hμ hR).net) η c ρ)
    (he : Curve.ExactUnions (planeNet (completedGround hμ hR).net) (ball 0 1) U V) :
    Curve.Gate.OpeningDual (planeNet (completedGround hμ hR).net)
      q.rail.gate.inner (ball 0 1) U V := by
  have hi : closure (interior (hole η ρ)) ⊆ ball (0:ℂ) 1 :=
    (closure_minimal (interior_subset.trans (hole_bound (le_refl ρ)))
      isClosed_closedBall).trans (closedBall_subset_ball (by linarith only [q.pos]))
  have hh := hp.channel.unions (q.windows hu hv)
    (ball_subset_ball (by linarith only [hc] : 1-c/8 ≤ 1)) hi he
  refine ⟨q.wing_bound,?_,?_,hp.gap,hh,he⟩
  · apply (hole_curve η ρ).mono
    rintro z ⟨hz,hn⟩
    have hw := (q.left_subset hz).resolve_left (fun h => hn (Or.inr h))
    have ht : z ∈ closure (interior (hole η ρ)) :=
      by_contra fun h => hn (Or.inl ⟨hw.1,h⟩)
    exact ⟨closure_mono interior_subset ht,fun h => hw.2 (interior_subset h)⟩
  · apply (hole_curve η ρ).mono
    rintro z ⟨hz,hn⟩
    have hw := (q.right_subset hz).resolve_left (fun h => hn (Or.inr h))
    have ht : z ∈ closure (interior (hole η ρ)) :=
      by_contra fun h => hn (Or.inl ⟨hw.1,h⟩)
    exact ⟨closure_mono interior_subset ht,fun h => hw.2 (interior_subset h)⟩

end Geometry.Roll.Twin
end UniqueCFT
end
