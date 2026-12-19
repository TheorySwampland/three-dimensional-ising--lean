module

public import StressTensor.IsingIII.DoubleCone.Boundary.Power.Bound

/-! With the radial growth removed, the tangential derivative controls
the difference of boundary values uniformly along the unit segment. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.Boundary

open Set Filter
open scoped Topology

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {F : ι → ℝ → ℝ → E} {a : ℝ} {N : ℕ}

/-- The entire parameter segment has a Lipschitz bound proportional
to the square of the radial variable. -/
theorem variation_bound (ha : 0 < a) (hb : PowerBound F a N) (hd : RadialDerivative F a)
    (i : ι) (hs : ∃ j, ∀ t ∈ Ioc 0 a, ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (F i t) (t ^ 2 • F j t s) s) :
    ∃ C : ℝ, ∀ t ∈ Ioc 0 a, ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1,
      ‖F i t s - F i t r‖ ≤ t ^ 2 * C * |s - r| := by
  obtain ⟨j, h⟩ := hs
  obtain ⟨C, hC⟩ := uniform_bound ha hb hd j
  refine ⟨C, fun t ht s hs r hr => ?_⟩
  have hbound (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      ‖t ^ 2 • F j t u‖ ≤ t ^ 2 * C := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)]
    exact mul_le_mul_of_nonneg_left (hC t ht u hu) (sq_nonneg t)
  rw [← Real.norm_eq_abs]
  exact (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := F i t) (f' := fun u => t ^ 2 • F j t u)
    (fun u hu => (h t ht u hu).hasDerivWithinAt) hbound hr hs

theorem difference_bound (ha : 0 < a) (hb : PowerBound F a N) (hd : RadialDerivative F a)
    (i : ι) (hs : ∃ j, ∀ t ∈ Ioc 0 a, ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (F i t) (t ^ 2 • F j t s) s) :
    ∃ C : ℝ, ∀ t ∈ Ioc 0 a, ‖F i t 1 - F i t 0‖ ≤ t ^ 2 * C := by
  obtain ⟨C, hC⟩ := variation_bound ha hb hd i hs
  refine ⟨C, fun t ht => ?_⟩
  simpa using hC t ht 1 ⟨zero_le_one, le_rfl⟩ 0 ⟨le_rfl, zero_le_one⟩

theorem difference_tendsto (ha : 0 < a) (hb : PowerBound F a N) (hd : RadialDerivative F a)
    (i : ι) (hs : ∃ j, ∀ t ∈ Ioc 0 a, ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (F i t) (t ^ 2 • F j t s) s) :
    Tendsto (fun t => F i t 1 - F i t 0) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ := difference_bound ha hb hd i hs
  have ht : Tendsto (fun t : ℝ => t ^ 2 * C) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (hid.pow 2).mul_const C
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht)
  filter_upwards [Ioc_mem_nhdsGT ha] with t ht'
  exact hC t ht'

end StressTensor.IsingIII.DoubleCone.Boundary
end
