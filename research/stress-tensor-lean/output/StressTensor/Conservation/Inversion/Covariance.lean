module

public import StressTensor.Conservation.Inversion.Pullback

/-! Kelvin covariance of the divergence of a symmetric traceless
three-dimensional tensor in components. Only a local transformation
identity near the differentiated point is used. -/

@[expose] public section
noncomputable section
namespace StressTensor.Conservation.Inversion

open Filter QFTInfra.Foundation UniqueCFT
open scoped Topology

variable {x : Point 2} {C : ℝ} {F G : Components}

private theorem slope_factor (x : Point 2) (d : Fin 3) (C : ℝ) :
    slope x d (fun z => C * sqLength z ^ 5) = C * (10 * sqLength x ^ 4 * x d) := by
  rw [slope, fderiv_const_mul (a := fun z => sqLength z ^ 5) ((differentiable_sq x).pow 5) C, fderiv_fun_pow 5 (differentiable_sq x),
    smul_apply, smul_eq_mul, smul_apply, smul_eq_mul, derivative_sq, basis, dotProduct_single]
  norm_num only [Nat.reduceSub, Nat.cast_ofNat, nsmul_eq_mul, mul_one]
  ring

private theorem slope_density (x : Point 2) {f : Point 2 → ℝ}
    (hf : DifferentiableAt ℝ f x) (d : Fin 3) (C : ℝ) :
    sqLength x * slope x d (fun z => C * sqLength z ^ 5 * f z) =
      10 * (x d * (C * sqLength x ^ 5 * f x)) + sqLength x * (C * sqLength x ^ 5 * slope x d f) := by
  have h : DifferentiableAt ℝ (fun z => C * sqLength z ^ 5) x :=
    ((differentiable_sq x).pow 5).const_mul C
  rw [slope_product d h hf, slope_factor]
  ring

/-- Clearing the two frame denominators costs two further powers of
squared radius beyond the primary weight. The same equality at the
level of divergences contains only one polynomial frame. -/
theorem covariance (hx : x ≠ 0)
    (hf : ∀ i j, DifferentiableAt ℝ (F i j) x)
    (hg : ∀ i j, DifferentiableAt ℝ (G i j) (Kelvin.inv x))
    (hs : ∀ i j, G i j (Kelvin.inv x) = G j i (Kelvin.inv x))
    (ht : ∑ i, G i i (Kelvin.inv x) = 0)
    (h : ∀ d b, pullback G d b =ᶠ[𝓝 x] fun z => C * sqLength z ^ 5 * F d b z)
    (b : Fin 3) :
    C * sqLength x ^ 5 * divergence F x b =
      ∑ j, divergence G (Kelvin.inv x) j * frame x j b := by
  have hd (d : Fin 3) :
      sqLength x * slope x d (pullback G d b) =
        10 * (x d * pullback G d b x) + sqLength x * (C * sqLength x ^ 5 * slope x d (F d b)) := by
    rw [(h d b).eq_of_nhds]
    unfold slope
    rw [(h d b).fderiv_eq]
    exact slope_density x (hf d b) d C
  have he : sqLength x * divergence (pullback G) x b =
      10 * (∑ d, x d * pullback G d b x) +
        sqLength x * (C * sqLength x ^ 5 * divergence F x b) := by
    simp only [divergence, Finset.mul_sum, hd, Finset.sum_add_distrib]
  rw [pullback_identity hx hg hs ht b] at he
  exact mul_left_cancel₀ (sqLength_pos hx).ne' (add_left_cancel he.symm)

theorem divergence_zero (hx : x ≠ 0) (hc : C ≠ 0)
    (hf : ∀ i j, DifferentiableAt ℝ (F i j) x)
    (hg : ∀ i j, DifferentiableAt ℝ (G i j) (Kelvin.inv x))
    (hs : ∀ i j, G i j (Kelvin.inv x) = G j i (Kelvin.inv x))
    (ht : ∑ i, G i i (Kelvin.inv x) = 0)
    (h : ∀ d b, pullback G d b =ᶠ[𝓝 x] fun z => C * sqLength z ^ 5 * F d b z)
    (hz : ∀ b, divergence G (Kelvin.inv x) b = 0) (b : Fin 3) :
    divergence F x b = 0 := by
  have he := covariance hx hf hg hs ht h b
  simp only [hz, zero_mul, Finset.sum_const_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero hc (pow_ne_zero 5 (sqLength_pos hx).ne'))

end StressTensor.Conservation.Inversion
end
