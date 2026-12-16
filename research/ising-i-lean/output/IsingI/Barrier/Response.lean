module

public import IsingI.Barrier.Basic
public import IsingI.Barrier.Compensation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear response at a finite separator

Spin reversal gives an exact hyperbolic cosine formula for the partition
ratio. Its global quadratic lower bound lets us minimize the zero-field
quadratic form first and take the weak-source limit only at fixed sources.
-/

@[expose] public section
noncomputable section
namespace IsingI.Barrier

open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS Filter
open scoped Classical Topology

variable {V : Type*} [Fintype V]

theorem pair_add_left (J : V → V → ℝ) (u v w : V → ℝ) :
    pair J (u + v) w = pair J u w + pair J v w := by
  simp only [pair, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem pair_add_right (J : V → V → ℝ) (u v w : V → ℝ) :
    pair J u (v + w) = pair J u v + pair J u w := by
  simp only [pair, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem pair_sub_left (J : V → V → ℝ) (u v w : V → ℝ) :
    pair J (u - v) w = pair J u w - pair J v w := by
  simp only [pair, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem pair_sub_right (J : V → V → ℝ) (u v w : V → ℝ) :
    pair J u (v - w) = pair J u v - pair J u w := by
  simp only [pair, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

theorem pair_smul_left (J : V → V → ℝ) (a : ℝ) (u v : V → ℝ) :
    pair J (a • u) v = a * pair J u v := by
  simp only [pair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem pair_smul_right (J : V → V → ℝ) (a : ℝ) (u v : V → ℝ) :
    pair J u (a • v) = a * pair J u v := by
  simp only [pair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc, mul_left_comm _ a]

private theorem avg_mul_energy (J : V → V → ℝ) (a : V → ℝ) (f : (V → Bool) → ℝ) :
    average J 0 (fun σ => f σ * fieldEnergy a σ) =
      ∑ i, a i * average J 0 (fun σ => f σ * sgn (σ i)) := by
  simp only [average, fieldEnergy, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => ?_
  ring

/-- The covariance form is the zero-field average of the product of observables. -/
theorem pair_eq_avg (J : V → V → ℝ) (u v : V → ℝ) :
    pair J u v = average J 0 (fun σ => fieldEnergy u σ * fieldEnergy v σ) := by
  rw [show (fun σ => fieldEnergy u σ * fieldEnergy v σ) =
    fun σ => fieldEnergy v σ * fieldEnergy u σ by funext σ; exact mul_comm _ _,
    avg_mul_energy, pair]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (fun σ => fieldEnergy v σ * sgn (σ i)) =
    fun σ => sgn (σ i) * fieldEnergy v σ by funext σ; exact mul_comm _ _,
    avg_mul_energy, Finset.mul_sum]
  simp only [correlation, mul_assoc]

theorem pair_comm (J : V → V → ℝ) (u v : V → ℝ) : pair J u v = pair J v u := by
  rw [pair_eq_avg, pair_eq_avg]
  simp only [mul_comm]

private theorem cosh_sub_one (x : ℝ) : Real.cosh x - 1 = 2 * Real.sinh (x / 2) ^ 2 := by
  have h := Real.cosh_two_mul (x / 2)
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.cosh_sq] at h
  linarith

theorem one_add_half_sq_le_cosh (x : ℝ) : 1 + x ^ 2 / 2 ≤ Real.cosh x := by
  have h : |x| / 2 ≤ Real.sinh (|x| / 2) :=
    Real.self_le_sinh_iff.mpr (div_nonneg (abs_nonneg _) (by norm_num))
  have hs := pow_le_pow_left₀ (div_nonneg (abs_nonneg x) (by norm_num : (0 : ℝ) ≤ 2)) h 2
  have he := cosh_sub_one |x|
  rw [Real.cosh_abs] at he
  rw [div_pow, sq_abs] at hs
  linarith

/-- Averaging the fields h and −h cancels all odd powers of the observable. -/
theorem exp_P_eq_avg_cosh (J : V → V → ℝ) (h : V → ℝ) :
    Real.exp (P J h) = average J 0 (fun σ => Real.cosh (fieldEnergy h σ)) := by
  have hm (a : V → ℝ) (σ : V → Bool) :
      mass J 0 σ * Real.exp (fieldEnergy a σ) = mass J a σ := by
    simpa only [zero_add, fieldEnergy] using (mass_field_add J 0 a σ).symm
  have hh (σ : V → Bool) : -fieldEnergy h σ = fieldEnergy (-h) σ := by
    simp [fieldEnergy]
  rw [P, Real.exp_sub, Real.exp_log (part_pos _ _), Real.exp_log (part_pos _ _), average]
  congr 1
  simp only [Real.cosh_eq, hh, ← mul_div_assoc, mul_add, hm]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
  change part J h = (part J h + part J (-h)) * (2 : ℝ)⁻¹
  rw [part_neg]
  ring

/-- Global quadratic lower bound, valid for signed fields. -/
theorem one_add_half_pair_le_exp_P (J : V → V → ℝ) (h : V → ℝ) :
    1 + pair J h h / 2 ≤ Real.exp (P J h) := by
  rw [exp_P_eq_avg_cosh, pair_eq_avg, ← average_const J 0 1]
  simp only [average, div_right_comm _ (part J 0) 2, ← add_div]
  apply div_le_div_of_nonneg_right _ (part_pos J 0).le
  rw [div_eq_mul_inv _ 2, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun σ _ => ?_
  have hm := mul_le_mul_of_nonneg_left (one_add_half_sq_le_cosh (fieldEnergy h σ))
    (mass_pos J 0 σ).le
  linarith

private theorem tendsto_scaled_cosh (x : ℝ) :
    Tendsto (fun t : ℝ => 2 * (Real.cosh (t * x) - 1) / t ^ 2) (𝓝[>] 0) (𝓝 (x ^ 2)) := by
  have hd : Tendsto (fun t : ℝ => t⁻¹ * Real.sinh (t * x / 2)) (𝓝[>] 0) (𝓝 (x / 2)) := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const x).div_const 2).sinh.tendsto_slope_zero_right
  have hs := (hd.pow 2).const_mul 4
  rw [show 4 * (x / 2) ^ 2 = x ^ 2 by ring] at hs
  refine hs.congr' ?_
  filter_upwards with t
  rw [cosh_sub_one, div_eq_mul_inv _ (t ^ 2), ← inv_pow]
  ring

/-- Quadratic response of the partition ratio at zero along a fixed direction. -/
theorem tendsto_exp_P_scaled (J : V → V → ℝ) (u : V → ℝ) :
    Tendsto (fun t : ℝ => 2 * (Real.exp (P J (t • u)) - 1) / t ^ 2)
      (𝓝[>] 0) (𝓝 (pair J u u)) := by
  have hE (t : ℝ) (σ : V → Bool) : fieldEnergy (t • u) σ = t * fieldEnergy u σ := by
    simp only [fieldEnergy, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
  have h := (tendsto_finsetSum Finset.univ (fun σ (_ : σ ∈ (Finset.univ : Finset (V → Bool))) =>
    (tendsto_scaled_cosh (fieldEnergy u σ)).const_mul (mass J 0 σ))).div_const (part J 0)
  rw [pair_eq_avg]
  simp only [average, ← sq]
  refine h.congr' ?_
  filter_upwards with t
  have hshift : Real.exp (P J (t • u)) - 1 =
      average J 0 (fun σ => Real.cosh (fieldEnergy (t • u) σ) - 1) := by
    rw [average_sub, average_const, exp_P_eq_avg_cosh]
  rw [hshift]
  simp only [average, hE, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  ring

/-- The product of the independent source partition ratios has additive
quadratic response. -/
theorem tendsto_exp_P_add_scaled (J : V → V → ℝ) (u v : V → ℝ) :
    Tendsto (fun t : ℝ => 2 * (Real.exp (P J (t • u) + P J (t • v)) - 1) / t ^ 2)
      (𝓝[>] 0) (𝓝 (pair J u u + pair J v v)) := by
  have tz : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hv := tendsto_exp_P_scaled J v
  have h₁ : Tendsto (fun t : ℝ => Real.exp (P J (t • v))) (𝓝[>] 0) (𝓝 1) := by
    have h : Continuous (fun t : ℝ => Real.exp (P J (t • v))) := by
      simp only [exp_P_eq_avg_cosh, average, fieldEnergy, Pi.smul_apply, smul_eq_mul]
      fun_prop
    simpa only [Function.comp_def, zero_smul, P, sub_self, Real.exp_zero] using
      (h.tendsto 0).comp tz
  have h := ((tendsto_exp_P_scaled J u).mul h₁).add hv
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards with t
  rw [Real.exp_add]
  ring

private theorem sum_field_sq_le (J : V → V → ℝ) (h : V → ℝ) :
    mass J 0 (fun _ => true) * (∑ i, h i) ^ 2 ≤ pair J h h * part J 0 := by
  rw [pair_eq_avg, average_mul_part]
  have hs := Finset.single_le_sum
    (f := fun σ => mass J 0 σ * (fieldEnergy h σ * fieldEnergy h σ))
    (fun σ _ => mul_nonneg (mass_pos J 0 σ).le (mul_self_nonneg _))
    (Finset.mem_univ (fun _ : V => true))
  simpa only [fieldEnergy, sgn, ↓reduceIte, mul_one, sq] using hs

/-- A minimizer of the zero-field quadratic form exists on the nonnegative
cone supported by F. The all-plus configuration bounds the total mass of b
on the sublevel set through zero, even for arbitrary signed couplings. -/
theorem exists_pair_min (J : V → V → ℝ) (F : Set V) (H : V → ℝ) :
    ∃ b : V → ℝ, 0 ≤ b ∧ (∀ i, i ∉ F → b i = 0) ∧
      ∀ c : V → ℝ, 0 ≤ c → (∀ i, i ∉ F → c i = 0) →
        pair J (H - b) (H - b) ≤ pair J (H - c) (H - c) := by
  let Q := fun b : V → ℝ => pair J (H - b) (H - b)
  let S := {b : V → ℝ | 0 ≤ b ∧ (∀ i, i ∉ F → b i = 0) ∧ Q b ≤ Q 0}
  have hQ : Continuous Q := by
    simp only [Q, pair, Pi.sub_apply]
    fun_prop
  have hc : IsClosed S := by
    have he : IsClosed {b : V → ℝ | ∀ i, i ∉ F → b i = 0} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply i) continuous_const
    exact isClosed_Ici.inter (he.inter (isClosed_le hQ continuous_const))
  let m := mass J 0 (fun _ => true)
  let R := (∑ i, H i) + Real.sqrt (Q 0 * part J 0 / m)
  have hK : IsCompact S := by
    refine (isCompact_Icc (a := (0 : V → ℝ)) (b := fun _ => R)).of_isClosed_subset hc ?_
    intro b hb
    refine ⟨hb.1, fun i => ?_⟩
    have hm : 0 < m := mass_pos _ _ _
    have hs := (sum_field_sq_le J (H - b)).trans
      (mul_le_mul_of_nonneg_right hb.2.2 (part_pos J 0).le)
    have hsq : ((∑ j, b j) - ∑ j, H j) ^ 2 ≤ Q 0 * part J 0 / m := by
      rw [le_div_iff₀ hm, mul_comm, sub_sq_comm]
      simpa only [Pi.sub_apply, Finset.sum_sub_distrib] using hs
    have hi : b i ≤ ∑ j, b j := Finset.single_le_sum (fun j _ => hb.1 j) (Finset.mem_univ i)
    change b i ≤ R
    unfold R
    linarith [Real.le_sqrt_of_sq_le hsq]
  have h0 : (0 : V → ℝ) ∈ S := ⟨le_rfl, fun _ _ => rfl, le_rfl⟩
  obtain ⟨b, hb, hmin⟩ := hK.exists_isMinOn ⟨0, h0⟩ hQ.continuousOn
  refine ⟨b, hb.1, hb.2.1, fun c hcn hcf => ?_⟩
  by_cases h : Q c ≤ Q 0
  · exact hmin (show c ∈ S from ⟨hcn, hcf, h⟩)
  · exact hb.2.2.trans (le_of_not_ge h)

/-- The supremum in the separator estimate is attained. -/
theorem exists_pair_max (J : V → V → ℝ) (F : Set V) (H : V → ℝ) :
    ∃ M : ℝ, IsGreatest {x | ∃ b : V → ℝ, 0 ≤ b ∧ (∀ i, i ∉ F → b i = 0) ∧
      x = 2 * pair J b H - pair J b b} M := by
  obtain ⟨b, hb, hf, hmin⟩ := exists_pair_min J F H
  refine ⟨_, ⟨b, hb, hf, rfl⟩, ?_⟩
  rintro x ⟨c, hc, hcF, rfl⟩
  have h := hmin c hc hcF
  simp only [pair_sub_left, pair_sub_right, pair_comm J H b, pair_comm J H c] at h
  linarith

/-- A pressure comparison at each positive scale suffices. There is no
continuity assumption on the choice of compensator as the scale varies. -/
theorem response_of_compensation {J : V → V → ℝ} {F : Set V} {u v : V → ℝ}
    (hc : ∀ t : ℝ, 0 < t → ∃ c : V → ℝ, 0 ≤ c ∧ (∀ i, i ∉ F → c i = 0) ∧
      P J (t • u + t • v - c) ≤ P J (t • u) + P J (t • v)) :
    ∃ b : V → ℝ, 0 ≤ b ∧ (∀ i, i ∉ F → b i = 0) ∧
      2 * pair J u v ≤ 2 * pair J b (u + v) - pair J b b := by
  obtain ⟨b, hb, hf, hmin⟩ := exists_pair_min J F (u + v)
  refine ⟨b, hb, hf, ?_⟩
  have hq : pair J (u + v - b) (u + v - b) ≤ pair J u u + pair J v v := by
    refine ge_of_tendsto (tendsto_exp_P_add_scaled J u v) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    obtain ⟨c, hcn, hcf, hp⟩ := hc t ht
    have hm := hmin (t⁻¹ • c) (smul_nonneg (inv_nonneg.mpr ht.le) hcn)
      (fun i hi => by simp [hcf i hi])
    have he : t • (u + v - t⁻¹ • c) = t • u + t • v - c := by
      rw [smul_sub, smul_inv_smul₀ ht.ne', smul_add]
    have hz := (one_add_half_pair_le_exp_P J _).trans (Real.exp_le_exp.mpr hp)
    rw [← he, pair_smul_left, pair_smul_right] at hz
    apply (le_div_iff₀ (sq_pos_of_pos ht)).mpr
    nlinarith only [hz, mul_le_mul_of_nonneg_left hm (sq_nonneg t)]
  rw [pair_sub_left, pair_sub_right, pair_sub_right, pair_comm J (u + v) b,
    pair_add_left J u v (u + v), pair_add_right J u, pair_add_right J v, pair_comm J v u] at hq
  linarith

omit [Fintype V] in
/-- Scaling the two sources leaves the same separating cut. -/
theorem Separates.smul {J : V → V → ℝ} {F : Set V} {u v : V → ℝ}
    (hs : Separates J F u v) (s t : ℝ) : Separates J F (s • u) (t • v) := by
  obtain ⟨S, hu, hv, hJ⟩ := hs
  exact ⟨S, fun i hi => by simp [hu i hi], fun i hi => by simp [hv i hi], hJ⟩

/-- Quadratic response for nonnegative sources separated by F, with one
nonnegative witness to be used in subsequent correlation estimates. -/
theorem response {J : V → V → ℝ} {F : Set V} {u v : V → ℝ}
    (hJ : ∀ i j, 0 ≤ J i j) (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : Separates J F u v) :
    ∃ b : V → ℝ, 0 ≤ b ∧ (∀ i, i ∉ F → b i = 0) ∧
      2 * pair J u v ≤ 2 * pair J b (u + v) - pair J b b := by
  apply response_of_compensation
  intro t ht
  obtain ⟨b, hb, hf, hP, _⟩ := compensation hJ
    (smul_nonneg ht.le hu) (smul_nonneg ht.le hv) (hs.smul t t)
  exact ⟨b, hb, hf, hP⟩

/-- The supremum form of the quadratic separator estimate (10). -/
theorem response_sSup {J : V → V → ℝ} {F : Set V} {u v : V → ℝ}
    (hJ : ∀ i j, 0 ≤ J i j) (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : Separates J F u v) :
    2 * pair J u v ≤ sSup {x | ∃ b : V → ℝ, 0 ≤ b ∧ (∀ i, i ∉ F → b i = 0) ∧
      x = 2 * pair J b (u + v) - pair J b b} := by
  obtain ⟨b, hb, hf, hq⟩ := response hJ hu hv hs
  obtain ⟨M, hM⟩ := exists_pair_max J F (u + v)
  rw [hM.csSup_eq]
  exact hq.trans (hM.2 ⟨b, hb, hf, rfl⟩)

end IsingI.Barrier
end
