module

public import UniqueCFT.Analysis.Rigidity.Profile.ExteriorSequence
import Mathlib.Tactic.Choose

/-! Compact-local tail bounds suffice for any separated limiting
configuration, even when the cutoff radius tends to zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open MeasureTheory Filter
open scoped Topology

variable {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {V : τ → Type*} [∀ e, NormedAddCommGroup (V e)] [∀ e, NormedSpace ℝ (V e)]
    [∀ e, CompleteSpace (V e)] {b d A : ℕ} {χ ζ : Vector → ℝ} {r s : ℝ}
    {C : ∀ e, V e ≃L[ℝ] V e} {f : ∀ e, Grid (Option ι × Fin 3) → V e}
    {D : Finset τ} {L : ∀ e, ℕ → V e →L[ℝ] ℝ}
    {y : ℕ → Grid (ι × Fin 3)} {ε N : ℕ → ℝ} {k : ℕ → ℕ}

theorem exterior_compact {x : Config ι}
    (h : ∀ e ∈ D, Scheme b (separation (Option ι)) (C e) (f e))
    (hχ : Cutoff χ r) (hζ : Cutoff ζ s) (hb : 2 ≤ b) (ha : 0 < A) (hd : 0 < d)
    (ho : ∀ e ∈ D, ∃ q m, |q| ≤ 1 ∧ Ward.Order q m (fun j => ((b:ℝ)^j)^3 • L e j))
    (hk : Tendsto k atTop atTop)
    (hp : ∀ᶠ n in atTop,
      let x := site b (k n) (y n)
      let H := (b:ℝ)^(k n)
      0 < ε n ∧ H ≤ (H*ε n)^d ∧ ‖x‖ + r*ε n ≤ H ∧
      (r+1)*ε n ≤ (separation ι).val x)
    (hx : x ∈ (separation ι).region)
    (hy : Tendsto (fun n => site b (k n) (y n)) atTop (𝓝 x))
    (ht : ∀ e ∈ D, ∀ Y, IsCompact Y → Y ⊆ (separation ι).region →
      ∃ c R M : ℝ, 0 < c ∧ 0 ≤ M ∧ ∀ t ∈ Y, ∀ z, R < ‖z‖ →
      ‖kernel b (C e) (f e) (extend t z)‖ ≤ M / ‖z‖^(3+c))
    (F : τ → ℕ → Grid (Fin 3) → ℝ)
    (hF : ∀ᶠ n in atTop, ∀ e ∈ D, ∀ z, F e n z =
      L e (k n) (normalized (C e) (f e) (k n) (extendGrid (y n) z)))
    (hr : Tendsto (fun n => N n - ∑ e ∈ D, ∑' z : Grid (Fin 3),
      truncate χ ζ (site b (k n) (y n)) (ε n) (((b:ℝ)^(k n))^A) (site b (k n) z) * F e n z)
      atTop (𝓝 0)) :
    Tendsto (fun n =>
      let x := site b (k n) (y n)
      let H := (b:ℝ)^(k n)
      N n - ∑ e ∈ D, (H^3 • L e (k n)) (∫ z, exterior χ x (ε n) z •
        kernel b (C e) (f e) (extend x z))) atTop (𝓝 0) := by
  obtain ⟨Y,hY,h₁,h₂⟩ := exists_compact_subset (separation ι).region_open hx
  choose! c R M hc hm hs using fun e he => ht e he Y hY h₂
  refine exterior_sequence h hχ hζ hb ha hd hc hm ho hk hp ?_ F hF hr
  have hH := (tendsto_pow_atTop_atTop_of_one_lt (base_one hb)).comp hk
  refine (eventually_all_finset D).mpr fun e he => ?_
  filter_upwards [hy.eventually (mem_interior_iff_mem_nhds.mp h₁),
    hH.eventually (eventually_ge_atTop (R e))] with n hn hn'
  have h₃ := pow_le_pow_right₀ (one_le_pow₀ (base_one hb).le (n := k n)) ha
  rw [pow_one] at h₃
  exact fun z hz => hs e he _ hn z (hn'.trans_lt (h₃.trans_lt hz))

end UniqueCFT.Rigidity.Profile
end
