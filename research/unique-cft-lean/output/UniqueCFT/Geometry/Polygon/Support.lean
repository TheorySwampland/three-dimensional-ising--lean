module

public import UniqueCFT.Geometry.Polygon.Shape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The normal support on the top side and first circular arc. Its
nonpositive value on every generating segment gives the exact cap,
with no approximation by the tangent cone. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Polygon

open Set Real Metric
open scoped Topology

/-- Linear functional measuring displacement in the outward normal. -/
def support (θ : ℝ) : ℂ →L[ℝ] ℝ :=
  sin θ • Complex.reCLM + cos θ • Complex.imCLM

theorem support_apply (θ : ℝ) (z : ℂ) :
    support θ z = sin θ * z.re + cos θ * z.im := rfl

theorem support_le (θ : ℝ) (z : ℂ) : support θ z ≤ ‖z‖ := by
  have he : (support θ z)^2 + (cos θ * z.re - sin θ * z.im)^2 = ‖z‖^2 := by
    rw [support_apply, Complex.sq_norm, Complex.normSq_apply]
    calc
      _ = (sin θ ^ 2 + cos θ ^ 2) * (z.re * z.re + z.im * z.im) := by ring
      _ = _ := by rw [sin_sq_add_cos_sq, one_mul]
  exact (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
    (by rw [sq_abs]; linarith only [he, sq_nonneg (cos θ * z.re - sin θ * z.im)]))

theorem support_normal (r θ : ℝ) : support θ (asComplex (r • normal θ)) = r := by
  simp only [support_apply, asComplex, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, normal]
  linarith only [congrArg (fun a => r*a) (sin_sq_add_cos_sq θ)]

variable {n : ℕ} {l r θ : ℝ} {z : ℂ}

theorem turn_pos (hn : 0 < n) : 0 < turn n := div_pos pi_pos (Nat.cast_pos.mpr hn)

theorem turn_mul (hn : 0 < n) : (n:ℝ) * turn n = π :=
  mul_div_cancel₀ _ (Nat.cast_pos.mpr hn).ne'

theorem support_edge (n : ℕ) (θ : ℝ) (j : Fin n) :
    support θ (edgeVector n j) = sin (θ + (j:ℝ) * turn n) := by
  rw [support_apply, edgeVector_re, edgeVector_im, sin_add]

theorem support_core (hθ : θ ∈ Icc 0 (turn n)) (hz : z ∈ core n l) :
    support θ z ≤ 0 := by
  obtain ⟨x,hx,rfl⟩ := hz
  rw [centerMap_apply, map_sum]
  apply Finset.sum_nonpos
  intro j _
  have hn : 0 < n := (Nat.zero_le j.val).trans_lt j.isLt
  have hj : (j:ℝ)+1 ≤ n := by exact_mod_cast (Nat.succ_le_of_lt j.isLt)
  have hp := turn_pos hn
  have ha : θ + (j:ℝ) * turn n ≤ π := by
    have h := mul_le_mul_of_nonneg_right hj hp.le
    rw [turn_mul hn] at h
    linarith only [h,hθ.2]
  have hl : 0 ≤ θ + (j:ℝ) * turn n :=
    add_nonneg hθ.1 (mul_nonneg (Nat.cast_nonneg _) hp.le)
  rw [map_smul, smul_eq_mul, support_edge]
  exact mul_nonpos_of_nonpos_of_nonneg (hx.2 j) (sin_nonneg_of_nonneg_of_le_pi hl ha)

theorem support_rounded (hθ : θ ∈ Icc 0 (turn n)) (hz : z ∈ rounded n l r) :
    support θ z < r := by
  obtain ⟨x,hx,hz⟩ := mem_rounded.mp hz
  rw [dist_eq_norm] at hz
  have he := (support_le θ (z-x)).trans_lt hz
  rw [map_sub] at he
  linarith only [he,support_core hθ hx]

theorem arc_outside (hθ : θ ∈ Icc 0 (turn n)) (l r : ℝ) :
    asComplex (r • normal θ) ∉ rounded n l r := by
  intro hz
  exact (support_rounded hθ hz).ne (support_normal _ _)

end UniqueCFT.Geometry.Polygon
end
