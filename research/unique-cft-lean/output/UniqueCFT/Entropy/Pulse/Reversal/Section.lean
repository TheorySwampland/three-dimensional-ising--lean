module

public import UniqueCFT.Entropy.Pulse.Reversal.Surface
public import UniqueCFT.Geometry.Pulse.ArmSlice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Spacelike sections and the position of their common semicircle.
Taking a slightly longer interval also covers the empty word. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse PulseWord Set

variable {R h τ k : ℝ}

variable {a u : ℝ} {side : Bool} {w v : Path}

open Metric

theorem Speed.sweep_graph (s : Speed R h τ k) (side : Bool) (w : Path) :
    ∃ f : Slice, SweepGraph R h τ k side w f := by
  have hL := duration_nonneg s.step.le w
  have hk : |k| * R < 1 := (mul_comm _ _).trans_lt s.subluminal
  obtain ⟨hb,hc⟩ := before k w s.step s.shoulder s.short (mul_pos s.shoulder s.step).le
  obtain ⟨f,hf⟩ := exists_slice_cap s.radius (add_pos_of_nonneg_of_pos hL zero_lt_one)
    (abs_nonneg k) hk (hasDerivAt_pathDrift h τ k w)
    (fun x y => pathBend_sub_le k w x y s.step s.shoulder s.short) hc hb side
  exact ⟨f,fun a ha => hf a ⟨ha.1,ha.2.trans (le_add_of_nonneg_right zero_le_one)⟩⟩

theorem Speed.sweep_inside (s : Speed R h τ k)
    (ha : a ∈ Ioo 0 (duration h w)) (hu : u ∈ Ioo (-R) R) :
    sweepPoint R h τ k side w a u ∈ outward R h τ k side w := by
  obtain ⟨_,hf⟩ := s.sweep_graph side w
  exact s.sweep_mem hf ha hu

theorem Speed.sweep_causal (s : Speed R h τ k) {f : Slice}
    (hf : SweepGraph R h τ k side w f) :
    ∀ x ∈ outward R h τ k side w, ∀ y ∈ f.graph, ¬spacelike x y → y ∈ outward R h τ k side w := by
  obtain ⟨hb,hc⟩ := before k w s.step s.shoulder s.short (mul_pos s.shoulder s.step).le
  rcases (duration_nonneg s.step.le w).eq_or_lt with hzero | hl
  · intro x hx
    have hx' : x ∈ rawArm R (duration h w) side (pathBend h τ k w) (pathDrift h τ k w) :=
      interior_subset hx
    have he := hx'.1.2.1.trans hx'.2.1
    rw [← hzero,hb,zero_mul,add_zero,add_zero] at he
    exact (lt_irrefl _ he).elim
  exact arm_causal hf hl s.radius (continuous_pathDrift _ _ _ _)
    (continuous_pathBend _ _ _ _) hc hb

theorem rim_circle (hR : 0 < R) (side : Bool) (hu : u ∈ Icc (-R) R) :
    rim R side u ∈ plane '' sphere (0 : ℂ) R := by
  let z : ℂ := ⟨orient side (width R u),u⟩
  have hsq : u^2 ≤ R^2 := sq_le_sq.mpr ((abs_le.mpr hu).trans (le_abs_self _))
  have hw : (width R u)^2 = R^2 - u^2 := Real.sq_sqrt (sub_nonneg.mpr hsq)
  have hn : ‖z‖^2 = R^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change orient side (width R u) * orient side (width R u) + u*u = R^2
    cases side <;> simp only [orient_true,orient_false,neg_mul_neg] <;> linarith only [hw]
  exact ⟨z,mem_sphere_zero_iff_norm.mpr ((sq_eq_sq₀ (norm_nonneg z) hR.le).mp hn),rfl⟩

theorem Speed.split_sweep (s : Speed R h τ k)
    (ha : a ∈ Ioo 0 (duration h (w++v))) (hu : u ∈ Ioo (-R) R)
    (hne : sweepPoint R h τ k side (w++v) a u ∉
      pathFrame h τ k side w '' (plane '' sphere (0 : ℂ) R)) :
    sweepPoint R h τ k side (w++v) a u ∈ outward R h τ k side w ∪
      pathFrame h τ k side w '' outward R h τ k side v := by
  rcases lt_trichotomy a (duration h w) with hl | he | hr
  · left
    rw [s.sweep_prefix _ _ _ hl.le]
    exact s.sweep_inside ⟨ha.1,hl⟩ hu
  · subst a
    rw [s.sweep_prefix _ _ _ le_rfl,s.sweep_finish] at hne
    exact (hne (mem_image_of_mem _ (rim_circle s.radius _ (Ioo_subset_Icc_self hu)))).elim
  right
  have ht : a-duration h w ∈ Ioo 0 (duration h v) := by
    rw [duration_append] at ha
    exact ⟨sub_pos.mpr hr,by linarith only [ha.2]⟩
  refine ⟨_,s.sweep_inside ht hu,?_⟩
  rw [← s.sweep_suffix _ _ _ ht.1.le,add_sub_cancel]

end UniqueCFT.Entropy.Pulse
end
