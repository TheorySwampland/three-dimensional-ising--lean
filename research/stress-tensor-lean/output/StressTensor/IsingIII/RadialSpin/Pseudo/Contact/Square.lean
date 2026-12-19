module

public import StressTensor.Cone.Vanishing

/-! At an orthogonal pair only the inner state needs a prescribed radial
energy. Positivity for bounded annular masks makes the linear term of
every clipped square vanish. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Pseudo

open Filter MeasureTheory UniqueCFT.Radial UniqueCFT.Transfer StressTensor.Cone
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {b : ℕ → ℝ} {μ : FieldLaw}
    {Δ t d : ℝ} {hs : IsScaleCovariant μ Δ} {r : Realization ν p b μ}
    {x y : Space μ} {J : TemperedField → ℝ}

private theorem linear_zero {u v : ℝ} (h : ∀ c : ℝ, 0 ≤ 2*c*u + v) : u = 0 := by
  by_contra hu
  have he := h ((-1-v)/u/2)
  rw [mul_div_cancel₀ _ two_ne_zero, div_mul_cancel₀ _ hu, sub_add_cancel] at he
  exact (neg_lt_zero.mpr one_pos).not_ge he

/-- This implication uses no symmetry of either state. Only the inserted
annular masks need to preserve the spin flip and the first two mirrors. -/
theorem vanish_of_masks (ht : 0 ≤ t) (hx : Mode hs d x) (ho : ⟪x,y⟫ = 0)
    (hn : ∀ W, Middle r Δ t W → Mask r Δ W → 0 ≤ sandwich hs t x y W)
    (hj : Middle r Δ t J) (hJ : MemLp (fun ω => J ω * y.val ω) 2 μ.toMeasure) :
    sandwich hs t x y J = 0 := by
  apply tendsto_nhds_unique (sandwich_clip_limit hs t x hJ hj.measurable)
  apply tendsto_const_nhds.congr
  intro n
  have hM := Nat.cast_nonneg (α := ℝ) n
  let F := fun ω => clip n (J ω)
  have hF : Middle r Δ t F := hj.map (continuous_clip n)
  have hb (ω) : ‖F ω‖ ≤ (n : ℝ) := by
    rw [Real.norm_eq_abs]
    exact clip_bound hM _
  have h₁ : MemLp (fun ω => F ω * y.val ω) 2 μ.toMeasure := by
    refine (Lp.memLp y.val).of_le_mul (hF.measurable.mul (Lp.aestronglyMeasurable _))
      (c := (n : ℝ)) (.of_forall fun ω => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb ω) (norm_nonneg _)
  have h₂ : MemLp (fun ω => F ω ^ 2 * y.val ω) 2 μ.toMeasure := by
    refine (Lp.memLp y.val).of_le_mul ((hF.measurable.pow 2).mul (Lp.aestronglyMeasurable _))
      (c := (n : ℝ)^2) (.of_forall fun ω => ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb ω) _) (norm_nonneg _)
  symm
  apply linear_zero (v := sandwich hs t x y (fun ω => F ω ^ 2))
  intro c
  have hm := hF.map (show Continuous (fun z => (c + z)^2) from
    (continuous_const.add continuous_id).pow 2)
  have hmask : Mask r Δ (fun ω => (c + F ω)^2) := by
    refine ⟨hm.measurable, ⟨(|c| + n)^2, sq_nonneg _, .of_forall fun ω => ⟨sq_nonneg _, ?_⟩⟩,
      hm.stable⟩
    rw [← sq_abs (c + _)]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans
      (add_le_add le_rfl (clip_bound hM _))) _
  have h := hn _ hm hmask
  rw [sandwich_square hs t c h₁ h₂, hx t ht, real_inner_smul_left x y _, ho,
    mul_zero, mul_zero, zero_add] at h
  exact h

end StressTensor.IsingIII.RadialSpin.Pseudo
end
