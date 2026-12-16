module

public import UniqueCFT.Entropy.Pulse.Reversal.Panel
public import UniqueCFT.Entropy.Pulse.Reflection
import Mathlib.Tactic.Ring

/-! Reflection exchanges the two lateral seams. Since a straight
endpoint has no residual bend or drift, its two-arm intersection is
preserved with the sign of the curvature reversed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse PulseWord Set

variable {R h τ k : ℝ}

variable {a u : ℝ} {side : Bool} {w v : Path}

open PulseWord.Algebra
open Sweep (CircleCover)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {Ω : H}

variable {p : Point} {T : VonNeumannAlgebra H}

theorem negative_trajectory (h τ k : ℝ) (w : Path) :
    pathBend h τ (-k) w = -pathBend h τ k w ∧
    pathDrift h τ (-k) w = -pathDrift h τ k w := by
  induction w with
  | nil => constructor <;> ext <;> simp [pathBend,pathDrift]
  | cons i w ih =>
    have he : strength (-k) i = -strength k i := by
      cases i with
      | flat => simp [strength]
      | pulse b => cases b <;> simp [strength]
    constructor <;> funext x <;>
      simp only [pathBend,pathDrift,ih.1,ih.2,he,Pi.neg_apply] <;> ring

theorem reflected_outward (R h τ k : ℝ) (side : Bool) (w : Path) :
    reflect '' outward R h τ k side w = outward R h τ (-k) side w := by
  rw [outward,outward,reflect_arm,(negative_trajectory h τ k w).1,
    (negative_trajectory h τ k w).2]

theorem reflected_crossing (hw : Path.Straight w) :
    reflect '' crossing R h τ k w ⊆ crossing R h τ (-k) w := by
  rintro _ ⟨p, ⟨hp, ⟨q,hq,rfl⟩⟩, rfl⟩
  refine ⟨(reflected_outward R h τ k true w) ▸ mem_image_of_mem reflect hp,
    ⟨_,(reflected_outward R h τ k false w.reverse) ▸ mem_image_of_mem reflect hq,?_⟩⟩
  obtain ⟨m,hm⟩ := hw
  simp [pathFrame_apply, move_reflect, endBend,endDrift,Path.coords,hm,Path.horizontal]

theorem reflected_sweep (R h τ k : ℝ) (side : Bool) (w : Path) (a u : ℝ) :
    reflect (sweepPoint R h τ k side w a u) = sweepPoint R h τ (-k) side w a (-u) := by
  rw [sweepPoint,reflect_cap,sweepPoint,(negative_trajectory h τ k w).1,
    (negative_trajectory h τ k w).2]
  rfl

private theorem commuted (J : Conjugation H) (A : VonNeumannAlgebra H) :
    J.image A.commutant ≤ (J.image A).commutant := by
  intro x hx
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro y hy
  have hh := VonNeumannAlgebra.mem_commutant_iff.mp
    (show J.push x ∈ A.commutant from hx) (J.push y) hy
  simpa only [Conjugation.push_twice] using J.push_commute hh

theorem Reflection.common (J : Reflection N Ω) (hw : Path.Straight w) :
    J.J.image (commonArm N R h τ k w) ≤ commonArm N R h τ (-k) w := by
  rw [commonArm,commonArm,J.J.image_join]
  refine join_mono ((commuted _ _).trans ?_) ?_
  · rw [J.J.image_join,J.image _ (isOpen_disk _),reflect_disk,
      J.image _ (outward_open _ _ _ _ _ _),reflected_outward]
  rw [J.image _ (crossing_open _ _ _ _ _)]
  exact N.mono (reflected_crossing hw)

theorem Reflection.local_image (J : Reflection N Ω)
    (h : p ∈ N.localRegion T) : reflect p ∈ N.localRegion (J.J.image T) := by
  obtain ⟨U,ho,hp,he⟩ := h
  refine ⟨reflect ⁻¹' U,ho.preimage continuous_reflect,by rw [mem_preimage,reflect_twice]; exact hp,?_⟩
  have hf : reflect ⁻¹' U ⊆ reflect '' U := by
    intro x hx
    exact ⟨_,hx,reflect_twice _⟩
  refine (N.mono hf).trans ?_
  rw [← J.image _ ho]
  exact J.J.image_mono he

theorem Speed.common_seam (s : Speed R h τ k) (hl : Local N.alg) (hr : PanelRepair N)
    (V : RailMotion N Ω R) (J : Reflection N Ω) (hw : Path.Straight w)
    (ha : a ∈ Ioo 0 (duration h w)) (hu : u = R ∨ u = -R) :
    sweepPoint R h τ k true w a u ∈ N.localRegion (commonArm N R h τ k w) := by
  rcases hu with rfl | rfl
  · exact s.upper_seam hl hr V hw ha
  have s' : Speed R h τ (-k) := ⟨s.radius,s.step,s.shoulder,s.short,by
    rw [abs_neg]; exact s.subluminal⟩
  have hm := J.local_image (s'.upper_seam hl hr V hw ha)
  have ht := J.common (R := R) (h := h) (τ := τ) (k := -k) hw
  rw [reflected_sweep,neg_neg] at hm
  rw [neg_neg] at ht
  obtain ⟨U,ho,hp,hU⟩ := hm
  exact ⟨U,ho,hp,hU.trans ht⟩

end UniqueCFT.Entropy.Pulse
end
