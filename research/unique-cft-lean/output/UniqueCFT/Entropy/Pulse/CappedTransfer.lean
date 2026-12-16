module

public import UniqueCFT.Geometry.Pulse.LayerRail
public import UniqueCFT.Entropy.Pulse.Notch
public import UniqueCFT.Entropy.Pulse.Deformation
import Mathlib.Tactic.Linarith

/-! Capped duality from the straight case, finite openings and the
three propagation inequalities. Every intermediate shape is an actual
guarded pair with positive cross-gap. A separate comparison between
paths in different frames is unnecessary. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry Geometry.Pulse Geometry.Wedge PulseWord PulseWord.Algebra Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {S : Wedge.System H} {Ω : H} {R h τ k a L β : ℝ}

namespace Capped

theorem lift_mono {i j : Rails a L} (hu : Layer.Lift i j β) : i ≤ j := by
  rcases hu with ⟨he,hf⟩ | ⟨he,hf⟩
  · exact ⟨hf.mono,he.symm.le⟩
  · refine ⟨he.le,fun x => ?_⟩
    have hl : a - i.k x ≤ a - j.k x := hf.mono x
    linarith only [hl]

/-- The only local opening required is strictly smaller than the
available gap. It may be absent when the change is identically zero. -/
structure Data (N : Net H) (Ω : H) (a L : ℝ) : Prop where
  seams : CapSeams N a L
  flat : ∀ (ha : 0 < a) (hL : 0 ≤ L),
    (N.alg (Rails.flat ha hL).capped).commutant = exterior N (Rails.flat ha hL)
  opening : ∀ {i j : Rails a L} {β : ℝ}, 0 < β → i.Guarded → j.Guarded →
    Layer.Margin i β → Layer.Margin j β → Layer.Lift i j β → i ≠ j →
    ∃ side, Unchanged i j side ∧ Nonempty (Notch N Ω i j side)

variable [TopologicalSpace.SeparableSpace H]
    (d : RailSchedule S.net Ω R) (D : CutData S) (v : Vacuum Ω)
    (hr : (spatialGain Ω).Represents Ω)

include d D v hr

theorem transfer (g : Data S.net Ω (2*R) L) :
    Layer.Transfer (fun i : Rails (2*R) L => (S.net.alg i.capped).commutant = exterior S.net i) where
  flat := g.flat
  retreat := by
    intro i j hi hj hji he hx
    rcases he with h | h
    · exact retreat d D g.seams v hr hi hj hji (side := false) h hx
    · exact retreat d D g.seams v hr hi hj hji (side := true) h hx
  lift := by
    intro i j β hβ hi hj h₁ h₂ hu he
    by_cases hij : i = j
    · exact hij ▸ he
    obtain ⟨side,ho,⟨n⟩⟩ := g.opening hβ hi hj h₁ h₂ hu hij
    exact lift d D g.seams v hr hi hj (lift_mono hu) ho n he

theorem duality (g : Data S.net Ω (2*R) L) {i : Rails (2*R) L} (hi : i.Guarded) :
    (S.net.alg i.capped).commutant = exterior S.net i :=
  (transfer d D v hr g).all hi

end Capped

namespace Speed

variable (s : Speed R h τ k) {w : Path}

theorem whole_le_capped (N : Net H) (hw : Path.Straight w) :
    wholeTube N R h τ k w ≤ N.alg (s.rails hw).capped := by
  apply join_le.mpr
  constructor
  · apply N.mono
    refine (s.rails hw).subset_capped (isOpen_railFrame _ (isOpen_disk _)) (s.initial_disk hw) ?_
    rintro _ ⟨p,hp,rfl⟩ _ hq
    exact spacelike_disk_tails (duration_nonneg s.step.le w) hp hq
  · apply N.mono
    refine (s.rails hw).subset_capped (isOpen_railFrame _ (isOpen_pathArm _ _ _ _ _ _))
      (s.arm_channel hw) ?_
    rintro _ ⟨p,hp,rfl⟩ _ hq
    exact s.spacelike_arm_tails hw hp hq

/-- It remains to propagate the two pieces across the initial
semicircle. The reverse inclusion was proved pointwise. -/
def Propagates (N : Net H) (s : Speed R h τ k) : Prop :=
  ∀ {w : Path} (hw : Path.Straight w), N.alg (s.rails hw).capped ≤
    N.alg ((railFrame R '' disk R) ∪ (railFrame R '' pathArm R h τ k true w))

theorem tubeDuality [TopologicalSpace.SeparableSpace H]
    (d : RailSchedule S.net Ω R) (D : CutData S) (v : Vacuum Ω)
    (hr : (spatialGain Ω).Represents Ω) (hp : Propagates S.net s)
    (g : ∀ w : Path, Path.Straight w → Capped.Data S.net Ω (2*R) (duration h w)) :
    TubeDuality S.net s := by
  intro w hw
  have he : wholeTube S.net R h τ k w = S.net.alg (s.rails hw).capped := by
    refine le_antisymm (s.whole_le_capped S.net hw) ?_
    have ht := hp hw
    rw [alg_union S.net (isOpen_railFrame _ (isOpen_disk _))
      (isOpen_railFrame _ (isOpen_pathArm _ _ _ _ _ _))] at ht
    exact ht
  rw [he]
  exact Capped.duality d D v hr (g w hw) (s.guarded hw)

end Speed
end UniqueCFT.Entropy.Pulse
end
