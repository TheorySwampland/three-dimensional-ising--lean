module

public import UniqueCFT.Geometry.Pulse.RailGuard
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith

/-! Elementary closure rules for the real Lipschitz bounds required
by the two guarded rails. They keep the size of the constant out of
the finite-layer construction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Layer

open Set

def Lip (f : ℝ → ℝ) : Prop := ∃ C : ℝ, ∀ x y, |f x - f y| ≤ C * |x-y|

namespace Lip

variable {f g : ℝ → ℝ}

theorem continuous (hf : Lip f) : Continuous f := by
  obtain ⟨C,h⟩ := hf
  have hl : LipschitzWith (⟨max 0 C, le_max_left _ _⟩ : NNReal) f := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    rw [Real.dist_eq, Real.dist_eq]
    exact (h x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  exact hl.continuous

theorem const (z : ℝ) : Lip (fun _ => z) := ⟨0, fun _ _ => by simp⟩

theorem identity : Lip (fun x => x) := ⟨1, fun _ _ => by simp⟩

theorem add (hf : Lip f) (hg : Lip g) : Lip (fun x => f x + g x) := by
  obtain ⟨C,h⟩ := hf
  obtain ⟨D,k⟩ := hg
  refine ⟨C+D,fun x y => ?_⟩
  rw [add_sub_add_comm, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h _ _) (k _ _))

theorem sub (hf : Lip f) (hg : Lip g) : Lip (fun x => f x - g x) := by
  obtain ⟨C,h⟩ := hf
  obtain ⟨D,k⟩ := hg
  refine ⟨C+D,fun x y => ?_⟩
  rw [sub_sub_sub_comm,add_mul]
  exact (abs_sub _ _).trans (add_le_add (h _ _) (k _ _))

theorem double (hf : Lip f) : Lip (fun x => 2 * f x) := by
  simpa only [two_mul] using hf.add hf

theorem min (hf : Lip f) (hg : Lip g) : Lip (fun x => min (f x) (g x)) := by
  obtain ⟨C,h⟩ := hf
  obtain ⟨D,k⟩ := hg
  refine ⟨max C D,fun x y => ?_⟩
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le
    ((h _ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)))
    ((k _ _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))))

theorem max (hf : Lip f) (hg : Lip g) : Lip (fun x => max (f x) (g x)) := by
  obtain ⟨C,h⟩ := hf
  obtain ⟨D,k⟩ := hg
  refine ⟨Max.max C D,fun x y => ?_⟩
  exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le
    ((h _ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)))
    ((k _ _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))))

end Lip

/-- A signed displacement, zero throughout both endpoint shoulders. -/
structure Profile (L : ℝ) (f : ℝ → ℝ) : Prop where
  lip : Lip f
  near : ∃ ε : ℝ, 0 < ε ∧ ∀ x, x ≤ ε ∨ L - ε ≤ x → f x = 0

variable {L a : ℝ} {f : ℝ → ℝ}

theorem Profile.zero (L : ℝ) : Profile L (fun _ => 0) :=
  ⟨Lip.const _,1,one_pos,fun _ _ => rfl⟩

theorem Profile.out (h : Profile L f) {x : ℝ} (hx : x ∉ Ioo 0 L) : f x = 0 := by
  obtain ⟨ε,hε,hz⟩ := h.near
  apply hz
  by_contra! hn
  exact hx ⟨hε.trans hn.1,by linarith only [hn.2,hε]⟩

theorem Profile.bounded (h : Profile L f) : ∃ M, ∀ x, f x ≤ M := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := L)).exists_bound_of_continuousOn
    h.lip.continuous.continuousOn
  refine ⟨max 0 M,fun x => ?_⟩
  by_cases hx : x ∈ Ioo 0 L
  · exact (le_abs_self _).trans ((hM _ (Ioo_subset_Icc_self hx)).trans (le_max_right _ _))
  rw [h.out hx]
  exact le_max_left _ _

end UniqueCFT.Geometry.Pulse.Layer
end
