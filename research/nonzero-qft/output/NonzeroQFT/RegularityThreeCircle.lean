module

public import Mathlib.Analysis.Complex.Hadamard

/-! Propagation of the transverse coefficient estimate along a complex line,
as in (A25) of the rotation audit. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Complex Function Metric Set

/-- The weight of the inner circle at unit radius when the outer circle has radius four. -/
def threeCircleWeight (r : ℝ) : ℝ := Real.log 4 / Real.log (4 / r)

theorem threeCircleWeight_mem_Ioo {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    threeCircleWeight r ∈ Ioo 0 1 := by
  have h₄ : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hr' := Real.log_neg hr hr₁
  rw [threeCircleWeight, Real.log_div (by norm_num) hr.ne']
  exact ⟨div_pos h₄ (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- The unit-radius value interpolates the two sphere bounds with their logarithmic
weights. Continuity on the closed outer disk suffices at its boundary. -/
theorem norm_one_le_of_three_circle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : ℂ → E} {r a b : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (hg : DiffContOnCl ℂ g (ball 0 4))
    (hin : ∀ z : ℂ, ‖z‖ = r → ‖g z‖ ≤ a) (hout : ∀ z : ℂ, ‖z‖ = 4 → ‖g z‖ ≤ b) :
    ‖g 1‖ ≤ a ^ threeCircleWeight r * b ^ (1 - threeCircleWeight r) := by
  have h₄ : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hr' := Real.log_neg hr hr₁
  have hl : Real.log r < Real.log 4 := hr'.trans h₄
  have hlog : Real.exp (Real.log 4) = 4 := Real.exp_log (by norm_num)
  have hexp {z : ℂ} (hz : z ∈ HadamardThreeLines.verticalClosedStrip (Real.log r) (Real.log 4)) :
      exp z ∈ closedBall 0 4 := by
    rw [mem_closedBall, dist_zero_right, Complex.norm_exp]
    exact (Real.exp_le_exp.mpr hz.2).trans_eq hlog
  have hreg : DiffContOnCl ℂ (g ∘ exp) (HadamardThreeLines.verticalStrip (Real.log r) (Real.log 4)) := by
    apply hg.comp differentiable_exp.diffContOnCl
    intro z hz
    rw [mem_ball, dist_zero_right, Complex.norm_exp, ← hlog]
    exact Real.exp_lt_exp.mpr hz.2
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : ℂ) 4).bddAbove_image hg.continuousOn_ball.norm
  have hbounded : BddAbove ((norm ∘ (g ∘ exp)) '' HadamardThreeLines.verticalClosedStrip
      (Real.log r) (Real.log 4)) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact hC ⟨exp z, hexp hz, rfl⟩
  have H := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' (z := 0)
    hl ⟨hr'.le, h₄.le⟩ hreg hbounded
    (fun z (hz : z.re = Real.log r) => hin _ (by rw [Complex.norm_exp, hz, Real.exp_log hr]))
    (fun z (hz : z.re = Real.log 4) => hout _ (by rw [Complex.norm_exp, hz, hlog]))
  have he : -Real.log r / (Real.log 4 - Real.log r) = 1 - threeCircleWeight r := by
    rw [threeCircleWeight, Real.log_div (by norm_num) hr.ne']
    field_simp [(sub_pos.mpr hl).ne']
    ring
  simpa only [Function.comp_apply, Complex.exp_zero, Complex.zero_re, zero_sub, he,
    sub_sub_cancel] using H

/-- Three-circle propagation retains a positive fraction of the exponential decay
of the coefficients on the inner disk. -/
theorem norm_one_le_exp_of_three_circle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : ℂ → E} {r A B γ d : ℝ} (hr : 0 < r) (hr₁ : r < 1) (hA : 0 ≤ A)
    (hg : DiffContOnCl ℂ g (ball 0 4))
    (hin : ∀ z : ℂ, ‖z‖ = r → ‖g z‖ ≤ A * Real.exp (-γ * d))
    (hout : ∀ z : ℂ, ‖z‖ = 4 → ‖g z‖ ≤ B) :
    ‖g 1‖ ≤ A ^ threeCircleWeight r * B ^ (1 - threeCircleWeight r) *
      Real.exp (-threeCircleWeight r * γ * d) := by
  apply (norm_one_le_of_three_circle hr hr₁ hg hin hout).trans_eq
  rw [Real.mul_rpow hA (Real.exp_nonneg _), ← Real.exp_mul,
    show (-γ * d) * threeCircleWeight r = -threeCircleWeight r * γ * d by ring]
  ring

/-- A family of coefficients on a complex normed space inherits a common exponential
rate throughout the central ball of radius `R / 16` from a neighborhood of `s₀`.
The inner radius and hence the interpolation weight are independent of the coefficient
and of the target point. -/
theorem exists_threeCircle_line_bound {V E J : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : J → V → E} {d : J → ℝ} {s₀ : V} {R δ A B γ : ℝ}
    (hR : 0 < R) (hδ : 0 < δ) (hs₀ : ‖s₀‖ ≤ R / 8) (hA : 0 ≤ A)
    (hg : ∀ j, DifferentiableOn ℂ (g j) (ball 0 R))
    (hsmall : ∀ j v, v ∈ ball s₀ δ → ‖g j v‖ ≤ A * Real.exp (-γ * d j))
    (hbig : ∀ j v, v ∈ ball 0 R → ‖g j v‖ ≤ B) :
    ∃ r ∈ Ioo (0 : ℝ) 1, ∀ s : V, ‖s‖ ≤ R / 16 → ∀ j,
      ‖g j s‖ ≤ A ^ threeCircleWeight r * B ^ (1 - threeCircleWeight r) *
        Real.exp (-threeCircleWeight r * γ * d j) := by
  let r := min (1/2 : ℝ) (δ/R)
  have hr : 0 < r := lt_min (by norm_num) (div_pos hδ hR)
  have h1 : r < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hrδ : r * R ≤ δ := (le_div_iff₀ hR).mp (min_le_right _ _)
  refine ⟨r, ⟨hr,h1⟩, fun s hs j => ?_⟩
  let L := fun z : ℂ => s₀ + z • (s - s₀)
  have hv : ‖s - s₀‖ ≤ 3 * R / 16 := (norm_sub_le _ _).trans (by linarith)
  have hL (z : ℂ) (hz : ‖z‖ ≤ 4) : L z ∈ ball 0 R := by
    rw [mem_ball, dist_zero_right]
    calc
      ‖L z‖ ≤ ‖s₀‖ + ‖z‖ * ‖s - s₀‖ := by simpa [L, norm_smul] using norm_add_le s₀ (z • (s-s₀))
      _ ≤ R / 8 + 4 * (3 * R / 16) := add_le_add hs₀ (mul_le_mul hz hv (norm_nonneg _) (by norm_num))
      _ < R := by linarith
  have hgL : DifferentiableOn ℂ (g j ∘ L) (closedBall 0 4) := by
    apply (hg j).comp (show Differentiable ℂ L by dsimp [L]; fun_prop).differentiableOn
    exact fun z hz => hL z (by simpa using hz)
  have hnear (z : ℂ) (hz : ‖z‖ = r) : L z ∈ ball s₀ δ := by
    rw [mem_ball, dist_eq_norm]
    simp only [L, add_sub_cancel_left, norm_smul, hz]
    exact (mul_lt_mul_of_pos_left (by linarith : ‖s - s₀‖ < R) hr).trans_le hrδ
  have h := norm_one_le_exp_of_three_circle (g := g j ∘ L) hr h1 hA
    (hgL.diffContOnCl_ball Subset.rfl) (fun z hz => hsmall j _ (hnear z hz))
    (fun z hz => hbig j _ (hL z hz.le))
  simpa [L] using h

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
