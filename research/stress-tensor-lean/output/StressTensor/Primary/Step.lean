module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A geometric partition with ratio (1+t²)/(1−t²) telescopes between
two fixed endpoints. A cubic defect per step would force a term of order t. -/

@[expose] public section
noncomputable section
namespace StressTensor.Primary

open Filter Set TopologicalSpace
open scoped Topology

variable {a b d t q : ℝ}

private theorem geometric_partition (ha : 0 < a) (hb : a < b) :
    ∀ᶠ n : ℕ in atTop,
      1 < (b/a)^((n:ℝ)⁻¹) ∧ ((b/a)^((n:ℝ)⁻¹))^n = b/a := by
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact ⟨Real.one_lt_rpow ((one_lt_div ha).mpr hb) (by positivity),
    Real.rpow_inv_natCast_pow (div_pos (ha.trans hb) ha).le hn.ne'⟩

private theorem telescope {n : ℕ} (ha : 0 < a) (hb : a < b) (hd : 0 < d)
    (ht : 0 < t) (ht' : t < 1) (hq : 1 < q) (he : q^n = b/a)
    (hr : (1-t^2)*q = 1+t^2) (F : ℝ → ℝ)
    (hF : ∀ s ∈ Icc a b, d*t^3 ≤ F (s/(1-t^2)) - F (s/(1+t^2))) :
    d * (b-a) / (2*b) ≤ F b / t - F a / t := by
  have hp : 0 < b := ha.trans hb
  have hm : 0 < 1-t^2 := by nlinarith
  let x (i : ℕ) := a*q^i
  have hx0 : x 0 = a := by simp [x]
  have hxn : x n = b := by unfold x; rw [he, mul_div_cancel₀ _ ha.ne']
  have hmon : Monotone x :=
    fun i j hij => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq.le hij) ha.le
  have hpos (i) : 0 < x i := ha.trans_le (hx0 ▸ hmon (Nat.zero_le i))
  have hle (i) (hi : i ≤ n) : x i ≤ b := (hmon hi).trans_eq hxn
  have hall (i) (hi : i ≤ n) :
      d * (x i-a) * t ≤ 2*b*(F (x i)-F a) := by
    induction i with
    | zero => simp [hx0]
    | succ i ih =>
      have hi' := Nat.le_of_succ_le hi
      let s := x i * (1+t^2)
      have heq : s = x (i+1) * (1-t^2) := by
        unfold s x
        rw [← hr, pow_succ]
        ring
      have hs : s ∈ Icc a b := by
        constructor
        · exact (hx0.symm.trans_le (hmon (Nat.zero_le i))).trans
            (le_mul_of_one_le_right (hpos i).le (by nlinarith))
        rw [heq]
        exact (mul_le_of_le_one_right (hpos _).le (by nlinarith)).trans (hle _ hi)
      have h₁ := hF s hs
      rw [show s/(1-t^2) = x (i+1) from (div_eq_iff hm.ne').mpr heq,
        show s/(1+t^2) = x i from mul_div_cancel_right₀ _ (by positivity)] at h₁
      have hx : x (i+1) - x i ≤ 2*b*t^2 := by
        calc
          _ = (x (i+1) + x i) * t^2 := by unfold s at heq; linarith
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [hle i hi', hle _ hi]) (sq_nonneg _)
      have hstep := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hd.le) ht.le)
      linarith only [hstep, mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*b by positivity), ih hi']
  have h := hall n le_rfl
  rw [hxn] at h
  rw [← sub_div, div_le_div_iff₀ (by positivity) ht]
  linarith

/-- A strictly positive cubic defect on a fixed interval contradicts
little-o(t) at its two endpoints. No uniform convergence of F/t is needed. -/
theorem no_positive_step {F : ℝ → ℝ → ℝ} (ha : 0 < a) (hb : a < b) (hd : 0 < d)
    (ha₀ : Tendsto (fun t => F a t / t) (𝓝[>] 0) (𝓝 0))
    (hb₀ : Tendsto (fun t => F b t / t) (𝓝[>] 0) (𝓝 0))
    (hF : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc a b,
      d*t^3 ≤ F (s/(1-t^2)) t - F (s/(1+t^2)) t) : False := by
  have hp := ha.trans hb
  let q (n : ℕ) := (b/a)^((n:ℝ)⁻¹)
  let u (n : ℕ) := Real.sqrt ((q n - 1) / (q n + 1))
  have hq : Tendsto q atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := b/a)).rpow
      (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop (Or.inl (by positivity))
    simpa using h
  have hu : Tendsto u atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have H := ((hq.sub_const 1).div (hq.add_const 1) (by norm_num)).sqrt
      simpa only [u, Pi.div_apply, sub_self, zero_div, Real.sqrt_zero] using H
    filter_upwards [geometric_partition ha hb] with n hn
    have he : 1 < q n := hn.1
    exact Real.sqrt_pos.mpr (div_pos (sub_pos.mpr he) (by linarith))
  have hl := (hb₀.sub ha₀)
  rw [sub_zero] at hl
  have hl' : 0 < d*(b-a)/(2*b) := by have : 0 < b-a := sub_pos.mpr hb; positivity
  have hU : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨n,⟨hn,he⟩,⟨ht,ht'⟩,hf,hh⟩ := ((geometric_partition ha hb).and
    (hu.eventually (hU.and (hF.and (hl.eventually_lt_const hl'))))).exists
  have hn' : 1 < q n := hn
  have hr : (1-u n^2)*q n = 1+u n^2 := by
    have hp' : 0 < q n + 1 := by linarith
    rw [show u n^2 = (q n-1)/(q n+1) from Real.sq_sqrt
      (div_nonneg (sub_nonneg.mpr hn'.le) hp'.le)]
    field_simp
    ring
  exact hh.not_ge (telescope ha hb hd ht ht' hn' he hr (fun s => F s (u n)) hf)

end StressTensor.Primary
end
