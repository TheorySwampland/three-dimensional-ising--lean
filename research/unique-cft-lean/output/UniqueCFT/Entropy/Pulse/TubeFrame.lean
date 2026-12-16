module

public import UniqueCFT.Entropy.Pulse.Reversal.Section
public import UniqueCFT.Geometry.Pulse.TubeSection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The same tube in the two endpoint frames. Reversing the word
exchanges the two semicircular edges and preserves each complete
lateral edge, including the affine continuations of a flat pulse. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse PulseWord Set

def outwardTube (R h τ k : ℝ) (side : Bool) (w : Path) : Set Point :=
  sweptTube R (duration h w) side (pathBend h τ k w) (pathDrift h τ k w)

def outwardEdge (R h τ k : ℝ) (side : Bool) (w : Path) : Set Point :=
  tubeEdge R (duration h w) side (pathBend h τ k w) (pathDrift h τ k w)

variable {R h τ k : ℝ} (s : Speed R h τ k) (w : Path)

theorem reverse_edge_point {u : ℝ} (hu : u ∈ ({-R,R} : Set ℝ)) (a : ℝ) :
    pathFrame h τ k true w (sweepPoint R h τ k false w.reverse a u) =
      sweepPoint R h τ k true w (duration h w - a) u := by
  have h₀ : width R u = 0 := by
    rcases hu with hu | hu
    · simp [show u = -R from hu, width]
    · simp [show u = R from hu, width]
  obtain ⟨hb,hc⟩ := reverse_trajectory h τ k w a
  simp only [pathFrame_apply, sweepPoint, move, Geometry.Pulse.cap, orient_true, orient_false,
    Prod.mk.injEq, h₀, hb, hc]
  refine ⟨?_,?_,trivial⟩ <;> ring

include s

private theorem reverse_final (u : ℝ) :
    pathFrame h τ k true w
        (sweepPoint R h τ k false w.reverse (duration h w.reverse) u) = rim R false u := by
  rw [s.sweep_finish, pathFrame_left, Homeomorph.apply_symm_apply]

theorem Speed.edge_image : pathFrame h τ k true w '' outwardEdge R h τ k false w.reverse =
    outwardEdge R h τ k true w := by
  apply Subset.antisymm
  · rintro _ ⟨_, ((⟨u,hu,rfl⟩|⟨u,hu,rfl⟩)|⟨⟨u,a⟩,⟨hu,ha⟩,rfl⟩), rfl⟩
    · exact Or.inl (Or.inr ⟨u,hu,s.sweep_finish true w u⟩)
    · exact Or.inl (Or.inl ⟨u,hu,(reverse_final s w u).symm⟩)
    · change a ∈ Icc 0 (duration h w.reverse) at ha
      rw [duration_reverse] at ha
      exact Or.inr ⟨(u, duration h w - a), ⟨hu,sub_nonneg.mpr ha.2,sub_le_self _ ha.1⟩,
        (reverse_edge_point w hu a).symm⟩
  · rintro _ ((⟨u,hu,rfl⟩|⟨u,hu,rfl⟩)|⟨⟨u,a⟩,⟨hu,ha⟩,rfl⟩)
    · exact ⟨_, Or.inl (Or.inr (mem_image_of_mem _ hu)), reverse_final s w u⟩
    · exact ⟨_, Or.inl (Or.inl (mem_image_of_mem _ hu)), (s.sweep_finish true w u).symm⟩
    · change a ∈ Icc 0 (duration h w) at ha
      have hi : duration h w - a ∈ Icc 0 (duration h w.reverse) := by
        rw [duration_reverse]
        exact ⟨sub_nonneg.mpr ha.2, sub_le_self _ ha.1⟩
      refine ⟨_, Or.inr ⟨(u,duration h w - a),⟨hu,hi⟩,rfl⟩,?_⟩
      exact (reverse_edge_point w hu _).trans (by rw [sub_sub_cancel]; rfl)

private theorem tube_margin_frame (p : Point) :
    0 < tubeMargin R (duration h w.reverse) false (pathBend h τ k w.reverse) p.2 ↔
      0 < tubeMargin R (duration h w) true (pathBend h τ k w)
        (pathFrame h τ k true w p).2 := by
  rw [tubeMargin_pos, tubeMargin_pos, (trajectory_end k w s.step s.shoulder s.short).1,
    (trajectory_end k w.reverse s.step s.shoulder s.short).1, duration_reverse,
    endBend_reverse]
  simp only [pathFrame_apply, move, orient_false, orient_true]
  apply and_congr_right
  intro _
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem Speed.tube_image :
    transport h τ k w '' outwardTube R h τ k false w.reverse =
      outwardTube R h τ k true w := by
  let F := pathFrame h τ k true w
  change F '' _ = _
  ext p
  obtain ⟨p,rfl⟩ := F.surjective p
  rw [F.injective.mem_set_image]
  change (0 < tubeMargin _ _ _ _ _ ∧ ∀ y ∈ outwardEdge _ _ _ _ false w.reverse, spacelike p y) ↔
    (0 < tubeMargin _ _ _ _ _ ∧ ∀ y ∈ outwardEdge _ _ _ _ true w, spacelike (F p) y)
  rw [tube_margin_frame s w, ← s.edge_image w]
  apply and_congr_right
  intro _
  simp only [forall_mem_image, pathFrame_right, F, transport_spacelike]

end UniqueCFT.Entropy.Pulse
end
