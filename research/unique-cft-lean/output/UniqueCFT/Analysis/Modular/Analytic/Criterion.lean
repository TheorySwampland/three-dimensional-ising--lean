module

public import UniqueCFT.Analysis.Modular.Invariant
public import UniqueCFT.Analysis.Modular.Strong
import Mathlib.Tactic.Linarith

/-! Two criteria for real multipliers of the bounded modular transform.
Zeros at the spectral endpoints do not obstruct injectivity. Symmetry
under reflection preserves the standard real subspace. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (S : StandardSubspace E) {f : ℝ → ℝ}

/-- Each low frequency window factors through a multiplier that is
nonzero in the interior. Clipping the denominator avoids any endpoint
division and keeps the quotient globally continuous. -/
theorem low_factor (hf : Continuous f) (h₀ : ∀ s : ℝ, 0 < s → s < 1 → f s ≠ 0) (n : ℕ) :
    ∃ G : E →L[ℂ] E, low S n = G * cfc f (transform S) := by
  let g (s : ℝ) := middle n s / f (clip n s)
  have hn (s : ℝ) : f (clip n s) ≠ 0 :=
    h₀ _ (clip_pos n s) ((clip_mem n s).2.trans_lt (sub_lt_self _ (threshold_pos _)))
  have hg : Continuous g := (middle_continuous n).div (hf.comp (clip_continuous n)) hn
  refine ⟨cfc g (transform S), ?_⟩
  rw [low, ← cfc_mul _ _ _ hg.continuousOn hf.continuousOn]
  apply cfc_congr
  intro s _
  change middle n s = middle n s / f (clip n s) * f s
  by_cases hs : middle n s = 0
  · rw [hs, zero_div, zero_mul]
  obtain ⟨hl, hu⟩ := middle_support hs
  have hc : clip n s = s := by
    rw [clip, min_eq_left (by linarith), max_eq_right hl.le]
  conv_rhs => rhs; rw [← hc]
  exact (div_mul_cancel₀ _ (hn s)).symm

/-- Strong convergence of all windowed vectors removes the cutoffs. -/
theorem cfc_injective_of_interior (hf : Continuous f)
    (h₀ : ∀ s : ℝ, 0 < s → s < 1 → f s ≠ 0) :
    Function.Injective (cfc f (transform S) : E →L[ℂ] E) := by
  intro x y he
  refine tendsto_nhds_unique (low_tendsto S x)
    ((low_tendsto S y).congr fun n => ?_)
  obtain ⟨G, hG⟩ := low_factor S hf h₀ n
  rw [hG, mul_apply_eq_comp, mul_apply_eq_comp, he]

/-- A symmetric real multiplier agrees with the same multiplier on
the symplectic complement. -/
theorem cfc_complement_of_reflect (hf : Continuous f) (hr : ∀ s, f (1 - s) = f s) :
    cfc f (transform S.symplComp) = cfc f (transform S) := by
  have h := transform_selfAdjoint S
  have hc : cfc (fun s : ℝ => 1 - s) (transform S) = transform S.symplComp := by
    change cfc (fun s => (1 : ℝ → ℝ) s - id s) (transform S) = _
    rw [cfc_sub (1 : ℝ → ℝ) id, cfc_one ℝ _ h, cfc_id ℝ _ h, transform_one_sub]
  rw [← hc, ← cfc_comp f _ _ h hf.continuousOn]
  exact cfc_congr (fun s _ => hr s)

/-- Intertwining of both projection blocks implies preservation of the
real subspace, even for multipliers vanishing at either endpoint. -/
theorem cfc_mem_of_reflect (hf : Continuous f) (hr : ∀ s, f (1 - s) = f s)
    {x : E} (hx : x ∈ S.toClosedSubmodule) :
    cfc f (transform S) x ∈ S.toClosedSubmodule := by
  have ht : transform S (cfc f (transform S) x) = cfc f (transform S) (transform S x) :=
    intertwine_cfc (B := (transform S).restrictScalars ℝ) (S := S) (T := S)
      (fun _ => rfl) hf x
  have he := intertwine_cfc (flip_transform S) hf x
  rw [cfc_complement_of_reflect S hf hr] at he
  rw [← proj_eq_self, proj_eq_sum, ht, he, ← map_add, ← proj_eq_sum, proj_eq_self.mpr hx]

end UniqueCFT.Modular
end
