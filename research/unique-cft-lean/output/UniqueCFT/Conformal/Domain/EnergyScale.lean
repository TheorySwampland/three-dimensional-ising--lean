module

public import UniqueCFT.Conformal.Domain.Heat
public import UniqueCFT.Conformal.Diamond.Graph

/-! Dyadic heat regularization of an unbounded field. An exponent below
one makes the change between adjacent regularizations summable in the
Hamiltonian graph norm. No commutation between the field and heat is used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {U : OneParameterUnitaryGroup E}

/-- The heat-regularized operator family of a field. The consistency
condition only relates evaluations at strictly positive times. -/
structure HeatField (S : Heat U) (β C : ℝ) where
  value : ℝ → E → E
  sub : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x y, value t (x - y) = value t x - value t y
  step : ∀ t : ℝ, 0 < t → t + t ≤ 1 → ∀ x, value (t + t) x = value t (S.T t x)
  bound : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x, ‖value t x‖ ≤ C * t ^ (-β) * ‖x‖

namespace HeatField

def scale (n : ℕ) : ℝ := (1 / 2 : ℝ)^n

def gain (β : ℝ) : ℝ := (1 / 2 : ℝ) ^ (1 - β)

theorem scale_mem (n : ℕ) : scale n ∈ Ioc (0 : ℝ) 1 :=
  ⟨by unfold scale; positivity, pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)⟩

theorem scale_add (n : ℕ) : scale (n + 1) + scale (n + 1) = scale n := by
  unfold scale
  rw [pow_succ]
  ring

theorem scale_tendsto : Tendsto scale atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)

variable {S : Heat U} {β C : ℝ} (A : HeatField S β C)

theorem gain_pos (β : ℝ) : 0 < gain β := Real.rpow_pos_of_pos (by norm_num) _

theorem gain_lt (hβ : β < 1) : gain β < 1 :=
  Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hβ)

theorem gain_pow (β : ℝ) (n : ℕ) : (scale n) ^ (-β) * scale n = (gain β)^n := by
  have hs := (scale_mem n).1
  rw [show (scale n) ^ (-β) * scale n = (scale n) ^ (1 - β) by
    rw [sub_eq_add_neg, Real.rpow_add hs, Real.rpow_one, mul_comm]]
  rw [scale, gain, ← Real.rpow_natCast_mul (by norm_num),
    ← Real.rpow_mul_natCast (by norm_num), mul_comm]

theorem increment (hC : 0 ≤ C) (hβ : β < 1) {x : E} (hx : x ∈ U.generatorDomain)
    (n : ℕ) : dist (A.value (scale n) x) (A.value (scale (n + 1)) x) ≤
      C * ‖energy U x‖ * gain β ^ n := by
  have hs := scale_mem (n + 1)
  have he : A.value (scale n) x =
      A.value (scale (n + 1)) (S.T (scale (n + 1)) x) := by
    have h := A.step _ hs.1 (by rw [scale_add]; exact (scale_mem n).2) x
    rwa [scale_add] at h
  rw [dist_comm, dist_eq_norm, he, ← A.sub _ hs]
  refine (A.bound _ hs _).trans ?_
  have hp := Real.rpow_pos_of_pos hs.1 (-β)
  calc
    _ ≤ C * scale (n + 1) ^ (-β) * (scale (n + 1) * ‖energy U x‖) :=
      mul_le_mul_of_nonneg_left (S.sub_le hs.1.le hx) (mul_nonneg hC hp.le)
    _ = C * ‖energy U x‖ * gain β ^ (n + 1) := by rw [← gain_pow]; ring
    _ ≤ _ := by
      rw [pow_succ, ← mul_assoc]
      exact mul_le_of_le_one_right
        (mul_nonneg (mul_nonneg hC (norm_nonneg _)) (pow_nonneg (gain_pos β).le _))
        (gain_lt hβ).le

end HeatField
end UniqueCFT.Diamond.Domain
end
