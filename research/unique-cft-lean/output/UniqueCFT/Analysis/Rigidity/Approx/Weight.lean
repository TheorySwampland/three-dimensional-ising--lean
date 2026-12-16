module

public import UniqueCFT.Analysis.Rigidity.Approx.Gauss
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Radii for a distinguished last variable. The last power n
is comparable with rⁿ, and all other variables have weight n+1.
A series missing every term through weight n is uniformly small
compared with rⁿ on shrinking polydiscs. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries Filter Set
open scoped Topology

variable {σ : Type} {f : MvPowerSeries σ ℂ}
    {w : (σ →₀ ℕ) →+ ℕ} {r s A ε : ℝ}

theorem weight_ball (σ : Type) [Finite σ] (n m : ℕ) :
    {i : Option σ →₀ ℕ | weight n i ≤ m}.Finite :=
  Finsupp.finite_of_nat_weight_le (fun i : Option σ => i.elim 1 (fun _ => n+1))
    (fun i => by cases i <;> simp) m

@[simp] theorem weight_single (n : ℕ) :
    weight n (Finsupp.single (none : Option σ) n) = n := by
  simp [weight,Finsupp.weight_single]

theorem degree_le_weight (n : ℕ) (d : Option σ →₀ ℕ) :
    d.degree ≤ weight n d := by
  rw [Finsupp.degree_apply,weight,Finsupp.weight_apply,Finsupp.sum]
  apply Finset.sum_le_sum
  intro i _
  cases i <;> simp [Nat.mul_succ]

theorem weight_le_degree (n : ℕ) (d : Option σ →₀ ℕ) :
    weight n d ≤ (n+1)*d.degree := by
  rw [Finsupp.degree_apply,weight,Finsupp.weight_apply,Finsupp.sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  cases i <;> simp [Nat.succ_mul,mul_comm]

theorem Bound.unweight {g : MvPowerSeries (Option σ) ℂ} {n : ℕ}
    (h : Bound g (weight n) r A) (hr : 0 < r) (hr' : r ≤ 1) : Conv g := by
  refine ⟨r^(n+1),by positivity,A,?_⟩
  intro t
  refine le_trans ?_ (h t)
  apply Finset.sum_le_sum
  intro d _
  rw [← pow_mul]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hr.le hr' (weight_le_degree n d)) (norm_nonneg _)

theorem Bound.shrink (h : Bound f w r A) (hr : 0 < r) (hs : 0 ≤ s) (hle : s ≤ r)
    {m : ℕ} (hz : ∀ i, w i < m → coeff i f = 0) :
    Bound f w s (A * (s/r)^m) := by
  intro t
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h t) (by positivity : 0 ≤ (s/r)^m))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun d _ => ?_
  rcases lt_or_ge (w d) m with hd|hd
  · simp [hz d hd]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    s ^ w d = r ^ w d * (s/r) ^ w d := by rw [← mul_pow,mul_div_cancel₀ _ hr.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by positivity) ((div_le_one hr).mpr hle) hd) (by positivity)

theorem Bound.eventually_power (h : Bound f w r A) (hr : 0 < r)
    (n : ℕ) (hz : ∀ i, w i ≤ n → coeff i f = 0) (he : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Bound f w s (ε*s^n) := by
  have hA := h.nonneg
  filter_upwards [Ioc_mem_nhdsGT hr,
    Ioc_mem_nhdsGT (by positivity : 0 < ε*r^(n+1)/(A+1))] with s hs ht
  have hp : 0 < s := hs.1
  have hl : A*s ≤ ε*r^(n+1) := by
    have hu := (le_div_iff₀ (by positivity : 0 < A+1)).mp ht.2
    linarith only [hu,hp]
  intro t
  refine le_trans (h.shrink hr hp.le hs.2 (m := n+1) (fun d hd => hz d (Nat.le_of_lt_succ hd)) t) ?_
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity : 0 < r^(n+1)),pow_succ s]
  calc
    _ = A*s*s^n := by ring
    _ ≤ ε*r^(n+1)*s^n := mul_le_mul_of_nonneg_right hl (by positivity)
    _ = _ := by ring

theorem Conv.eventually_small (h : Conv f) (hz : constantCoeff f = 0) (he : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), Bound f Finsupp.degree r ε := by
  obtain ⟨r,hr,A,h⟩ := h
  have hv : ∀ d, Finsupp.degree d ≤ 0 → coeff d f = 0 := by
    intro d hd
    rw [(Finsupp.degree_eq_zero_iff d).mp (Nat.eq_zero_of_le_zero hd)]
    exact hz
  simpa using h.eventually_power hr 0 hv he

theorem Conv.weighted {g : MvPowerSeries (Option σ) ℂ} (h : Conv g) (n : ℕ) :
    ∃ A : ℝ, ∀ᶠ r in 𝓝[>] (0:ℝ), Bound g (weight n) r A := by
  obtain ⟨r,hr,A,h⟩ := h.bound
  refine ⟨A,?_⟩
  filter_upwards [Ioc_mem_nhdsGT hr.1] with s hs
  exact (h.raise hr.1.le hr.2 (degree_le_weight n)).mono hs.1.le hs.2

theorem Conv.weighted_small {g : MvPowerSeries (Option σ) ℂ} (h : Conv g)
    (n : ℕ) (hz : ∀ i, weight n i ≤ n → coeff i g = 0) (he : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), Bound g (weight n) r (ε*r^n) := by
  obtain ⟨r,hr,A,h⟩ := h.bound
  exact (h.raise hr.1.le hr.2 (degree_le_weight n)).eventually_power hr.1 n hz he

end UniqueCFT.Rigidity.Approx
end
