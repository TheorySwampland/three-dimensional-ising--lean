module

public import UniqueCFT.Analysis.Rigidity.Profile.Decay
import Mathlib.Tactic.Positivity

/-! Construction of the separated smooth kernel. Only single-coordinate
difference bounds are required on the integer table. The rescaling
errors may have a different polynomial growth exponent. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open Set Filter
open scoped Topology ContDiff

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [NormedSpace ℝ V]

structure Scheme (b : ℕ) (δ : Gap ι) (C : V ≃L[ℝ] V) (f : Grid ι → V) : Prop where
  base : 2 ≤ b
  change : ∃ Q : ℕ, ∀ p, Control δ Q p (drift b C f)
  pure : ∃ Q : ℕ, ∀ p i, Control δ Q p (diff (List.replicate p i) f)

namespace Scheme

variable [CompleteSpace V] {b : ℕ} {δ : Gap ι} {C : V ≃L[ℝ] V} {f : Grid ι → V}
    {x : Point ι} (h : Scheme b δ C f)
include h

theorem regular : Regular b (normalized C f) δ.region := by
  apply regular_of_estimate h.base
  intro x hx q
  obtain ⟨r,a,M,hr,ha,hM,hw⟩ := δ.window h.base hx
  have hd : 0 < rate b q := by
    have := base_pos h.base
    unfold rate
    positivity
  let T := C.symm.toContinuousLinearMap
  refine ⟨r,hr,?_,?_⟩
  · obtain ⟨Q,hQ⟩ := h.change
    obtain ⟨p,hp⟩ := order_exists h.base hd ‖T‖ Q
    refine (hQ p).estimate h.base ha hM hw (norm_nonneg T) (norm_nonneg T) ?_ hp
    intro n z
    rw [normalized_error,←pow_succ']
    exact norm_power T _ _
  obtain ⟨Q,hQ⟩ := h.pure
  obtain ⟨p,hp⟩ := order_exists h.base hd ‖T‖ Q
  refine ⟨p,fun i => (hQ p i).estimate h.base ha hM hw zero_le_one (norm_nonneg T) ?_ hp⟩
  intro n z
  rw [normalized_mixed,one_mul]
  exact norm_power T _ _

theorem smooth : ContDiffOn ℝ ∞ (kernel b C f) δ.region :=
  h.regular.smooth δ.region_open []

theorem limit (hx : x ∈ δ.region) :
    Tendsto (fun n => normalized C f n (cell b n x)) atTop (𝓝 (kernel b C f x)) :=
  h.regular.converges hx

theorem scale (hx : x ∈ δ.region) :
    kernel b C f ((b:ℝ) • x) = C (kernel b C f x) :=
  h.regular.kernel_scale hx

theorem scale_iterate (hx : x ∈ δ.region) (m : ℕ) :
    kernel b C f ((b:ℝ)^m • x) = (C.toContinuousLinearMap^m) (kernel b C f x) := by
  induction m with
  | zero => rw [pow_zero,one_smul,pow_zero,one_apply_eq_self]
  | succ m ih =>
    have hp := pow_pos (base_pos h.base) m
    have hz : (b:ℝ)^m • x ∈ δ.region := by
      change 0 < δ.val _
      rw [δ.scale _ hp]
      exact mul_pos hp hx
    rw [pow_succ',mul_smul,h.scale hz,ih,pow_succ',mul_apply_eq_comp]
    rfl

end Scheme
end UniqueCFT.Rigidity.Profile
end
