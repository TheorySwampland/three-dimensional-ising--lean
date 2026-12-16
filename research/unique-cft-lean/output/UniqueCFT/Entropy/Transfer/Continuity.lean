module

public import UniqueCFT.Entropy.Transfer.Draw
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Continuity of the density on fixed finite alphabets, allowing vanishing atoms. -/

@[expose] public section
noncomputable section

namespace UniqueCFT.Entropy.Transfer

open Filter MeasureTheory Mixing
open scoped Topology

variable {A B Ω : Type*} [Fintype A] [Fintype B] [MeasurableSpace Ω] {μ : Measure Ω}
    {T : ℕ → A → B → ℝ} {U : A → B → ℝ} {C : ℝ}

theorem tendsto_of_sq_zero {x : ℕ → ℝ} (h : Tendsto (fun n => x n ^ 2) atTop (𝓝 0))
    (hx : ∀ n, 0 ≤ x n) : Tendsto x atTop (𝓝 0) := by
  simpa only [Real.sqrt_sq (hx _), Real.sqrt_zero] using h.sqrt

private lemma atom_error_tendsto
    (hp : ∀ n a b, 0 ≤ T n a b) (hC : ∀ᶠ n in atTop, ∀ a b, |density (T n) a b| ≤ C)
    (ht : ∀ a b, Tendsto (fun n => T n a b) atTop (𝓝 (U a b))) (a : A) (b : B) :
    Tendsto (fun n => row (T n) a * col (T n) b *
      (density (T n) a b - density U a b) ^ 2) atTop (𝓝 0) := by
  have hv : Tendsto (fun n => row (T n) a * col (T n) b) atTop
      (𝓝 (row U a * col U b)) :=
    (tendsto_finsetSum _ fun j _ => ht a j).mul (tendsto_finsetSum _ fun i _ => ht i b)
  by_cases h : row U a * col U b = 0
  · rw [h] at hv
    have hz : density U a b = 0 := by simp [density, h]
    simp only [hz, sub_zero]
    have hu := hv.mul_const (C ^ 2)
    rw [zero_mul] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · exact Eventually.of_forall fun n => mul_nonneg
        (mul_nonneg (row_nonneg (hp n) _) (col_nonneg (hp n) _)) (sq_nonneg _)
    filter_upwards [hC] with n hn
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (row_nonneg (hp n) _) (col_nonneg (hp n) _))
    exact sq_le_sq.mpr ((hn a b).trans (le_abs_self _))
  · have hs : Tendsto (fun n => density (T n) a b) atTop (𝓝 (density U a b)) :=
      (ht a b).div hv h
    simpa only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using
      hv.mul ((hs.sub_const (density U a b)).pow 2)

variable [IsFiniteMeasure μ]

theorem Draw.tendsto_density_dist (D : ∀ n, Draw μ (T n))
    (hp : ∀ n a b, 0 ≤ T n a b) (hC : ∀ᶠ n in atTop, ∀ a b, |density (T n) a b| ≤ C)
    (ht : ∀ a b, Tendsto (fun n => T n a b) atTop (𝓝 (U a b))) :
    Tendsto (fun n => dist ((D n).lift (density (T n))) ((D n).lift (density U)))
      atTop (𝓝 0) := by
  refine tendsto_of_sq_zero ?_ (fun n => dist_nonneg)
  simp_rw [Draw.dist_sq, Finset.mul_sum, ← mul_assoc, mul_comm (col _ _)]
  simpa using tendsto_finsetSum Finset.univ fun b _ =>
    tendsto_finsetSum Finset.univ fun a _ => atom_error_tendsto hp hC ht a b

/-- A bounded test evaluated on labels which stabilize almost surely has
an L² limit on the same coupling. -/
lemma Draw.tendsto_fixed_test (D : ∀ n, Draw μ (T n)) (F : A → B → ℝ)
    {f : Ω → ℝ} (he : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, F ((D n).left ω) ((D n).right ω) = f ω) :
    ∃ v : Lp ℝ 2 μ, Tendsto (fun n => (D n).lift F) atTop (𝓝 v) ∧ v =ᵐ[μ] f := by
  let u (n : ℕ) (ω : Ω) := F ((D n).left ω) ((D n).right ω)
  have hm (n : ℕ) : AEStronglyMeasurable (u n) μ := ((D n).measurable F).aestronglyMeasurable
  have ht : ∀ᵐ ω ∂μ, Tendsto (fun n => u n ω) atTop (𝓝 (f ω)) := by
    filter_upwards [he] with ω hω
    exact tendsto_const_nhds.congr' (hω.mono fun n hn => hn.symm)
  obtain ⟨M, hM⟩ := exists_abs_bound F
  have hfm := aestronglyMeasurable_of_tendsto_ae atTop hm ht
  have hf : ∀ᵐ ω ∂μ, |f ω| ≤ M := by
    filter_upwards [he] with ω hω
    obtain ⟨n, hn⟩ := hω.exists
    exact hn ▸ hM _ _
  have hf2 : MemLp f 2 μ := MemLp.of_bound hfm M (by simpa only [Real.norm_eq_abs] using hf)
  refine ⟨hf2.toLp f, ?_, hf2.coeFn_toLp⟩
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_sq_zero ?_ (fun n => dist_nonneg)
  have hd := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n ω => (u n ω - f ω) ^ 2) (f := fun _ => (0 : ℝ)) (fun _ => (M + M) ^ 2)
    (fun n => ((hm n).sub hfm).pow 2) (integrable_const _)
  simp only [integral_zero] at hd
  have hb (n : ℕ) : ∀ᵐ ω ∂μ, ‖(u n ω - f ω) ^ 2‖ ≤ (M + M) ^ 2 := by
    filter_upwards [hf] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.mpr ((abs_sub _ _).trans
      ((add_le_add (hM _ _) hω).trans (le_abs_self _)))
  have ht' : ∀ᵐ ω ∂μ, Tendsto (fun n => (u n ω - f ω) ^ 2) atTop (𝓝 0) := by
    filter_upwards [he] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hω] with n hn
    simp [u, hn]
  refine (hd hb ht').congr fun n => ?_
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub ((D n).lift F) (hf2.toLp f), (D n).lift_ae F,
    hf2.coeFn_toLp] with ω h h₁ h₂
  simp only [h, Pi.sub_apply, h₁, h₂, Real.inner_apply, sq, u]

end UniqueCFT.Entropy.Transfer
end
