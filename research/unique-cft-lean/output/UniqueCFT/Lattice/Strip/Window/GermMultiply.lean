module

public import UniqueCFT.Lattice.Strip.Window.GermRealization

/-! Essentially bounded readings act on real L². Adapted bounded
readings preserve the subspace of vectors measurable on a smaller
sigma-algebra. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Germ

open MeasureTheory

variable {Ξ : Type*} {m : MeasurableSpace Ξ} [m₀ : MeasurableSpace Ξ]
    {ρ : Measure Ξ} {f : Ξ → ℝ}

theorem mul_mem (hf : Measurable f) (hb : ∃ C : ℝ, ∀ᵐ x ∂ρ, |f x| ≤ C)
    (v : Lp ℝ 2 ρ) : MemLp (fun x => f x * v x) 2 ρ := by
  obtain ⟨C, hC⟩ := hb
  refine (Lp.memLp v).of_le_mul (c := C)
    (hf.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v)) ?_
  filter_upwards [hC] with x hx
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

/-- The ambient multiplier, characterized by almost-everywhere evaluation. -/
theorem exists_mul (hf : Measurable f) (hb : ∃ C : ℝ, ∀ᵐ x ∂ρ, |f x| ≤ C) :
    ∃ A : Lp ℝ 2 ρ →L[ℝ] Lp ℝ 2 ρ, ∀ v, A v =ᵐ[ρ] fun x => f x * v x := by
  let M := fun v => (mul_mem hf hb v).toLp _
  have he (v : Lp ℝ 2 ρ) : M v =ᵐ[ρ] fun x => f x * v x := (mul_mem hf hb v).coeFn_toLp
  let T : Lp ℝ 2 ρ →ₗ[ℝ] Lp ℝ 2 ρ := {
    toFun := M
    map_add' := by
      intro u v
      apply Lp.ext
      filter_upwards [he (u+v), he u, he v, Lp.coeFn_add u v, Lp.coeFn_add (M u) (M v)]
        with x h hu hv ha hb'
      simp only [h, ha, hb', Pi.add_apply, hu, hv, mul_add]
    map_smul' := by
      intro c u
      change M (c • u) = c • M u
      apply Lp.ext
      filter_upwards [he (c • u), he u, Lp.coeFn_smul c u, Lp.coeFn_smul c (M u)]
        with x h hu ha hb'
      simp only [h, ha, hb', Pi.smul_apply, smul_eq_mul, hu, mul_left_comm (f x)] }
  refine ⟨T.mkContinuous hb.choose ?_, he⟩
  intro v
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [he v, hb.choose_spec] with x hx hc
  change ‖M v x‖ ≤ _
  rw [hx, norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)

theorem mul_adapted (hf : Measurable[m] f) {A : Lp ℝ 2 ρ →L[ℝ] Lp ℝ 2 ρ}
    (he : ∀ v, A v =ᵐ[ρ] fun x => f x * v x) {u : Lp ℝ 2 ρ}
    (hu : u ∈ lpMeas ℝ ℝ m 2 ρ) : A u ∈ lpMeas ℝ ℝ m 2 ρ :=
  mem_lpMeas_iff_aestronglyMeasurable.mpr ((hf.aestronglyMeasurable.mul
    (mem_lpMeas_iff_aestronglyMeasurable.mp hu)).congr (he u).symm)

end UniqueCFT.StripWindow.Germ
end
