module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith

/-!
# One extraction for countably many approximations

At each precision it suffices to approximate a given reading by one
fixed random variable in probability, uniformly in the tail. Agreement
at two successive precisions gives a summable bound for the differences
of the fixed variables. Their limsup therefore supplies a measurable
representative in any prescribed local sigma algebra.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Coupling

open Filter MeasureTheory
open scoped Topology ENNReal

def tolerance (n : ℕ) : ℝ := (2⁻¹ : ℝ) ^ n

theorem tolerance_pos (n : ℕ) : 0 < tolerance n := by
  unfold tolerance
  positivity

private theorem summable_tolerance : Summable tolerance :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

private theorem approximate_limit {x y : ℕ → ℝ}
    (h : ∀ᶠ m in atTop, dist (x m) (y m) ≤ tolerance m ∧
      dist (x m) (y (m + 1)) ≤ tolerance (m + 1)) :
    Tendsto x atTop (𝓝 (limsup y atTop)) := by
  have hs : Summable (fun n => dist (y n) (y (n+1))) := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 h
    apply (summable_nat_add_iff N).mp
    have ht := (summable_nat_add_iff N).mpr (summable_tolerance.mul_left 2)
    refine Summable.of_nonneg_of_le (fun _ => dist_nonneg) (fun n => ?_) ht
    obtain ⟨h₁, h₂⟩ := hN (n + N) (Nat.le_add_left _ _)
    have hd := (dist_triangle_left (y (n + N)) (y (n + N + 1)) (x (n + N))).trans
      (add_le_add h₁ h₂)
    refine hd.trans ?_
    simp only [tolerance, pow_succ]
    rw [two_mul]
    exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) (by norm_num))
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hs)
  rw [hz.limsup_eq]
  apply tendsto_of_tendsto_of_dist hz
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    summable_tolerance.tendsto_atTop_zero
  exact h.mono fun _ h' => (dist_comm _ _).trans_le h'.1

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

private theorem ae_of_bound {A : ℕ → Set Ω}
    (h : ∀ᶠ n in atTop, P.real (A n) ≤ tolerance n) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ A n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  let B (n : ℕ) := if N ≤ n then A n else ∅
  have hb n : P (B n) ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
    unfold B
    split
    · rename_i hn
      have hh := ENNReal.ofReal_le_ofReal (hN n hn)
      rwa [ofReal_measureReal, tolerance, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos
        (by norm_num), ENNReal.ofReal_ofNat] at hh
    · simp
  have ht : (∑' n, P (B n)) ≠ ∞ := ne_top_of_le_ne_top
    (by rw [ENNReal.tsum_geometric_two]; exact ENNReal.ofNat_ne_top) (tsum_le_tsum hb)
  filter_upwards [ae_eventually_notMem ht] with ω hω
  filter_upwards [hω, eventually_ge_atTop N] with n hn hn'
  simpa [B, hn'] using hn

/-- The same extraction works for every member of the countable family.
The limit is expressed explicitly in terms of its approximants. -/
theorem exists_approximation_subsequence [Countable ι]
    {X Y : ι → ℕ → Ω → ℝ}
    (h : ∀ i m, ∀ᶠ n in atTop,
      P.real {ω | tolerance m ≤ dist (X i n ω) (Y i m ω)} ≤ tolerance m) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ i, ∀ᵐ ω ∂P,
      Tendsto (fun n => X i (s n) ω) atTop (𝓝 (limsup (fun n => Y i n ω) atTop)) := by
  obtain ⟨e, he⟩ := exists_injective_nat ι
  have hf (m : ℕ) : (e ⁻¹' Set.Iic m).Finite := (Set.finite_Iic m).preimage he.injOn
  obtain ⟨s, hs, ht⟩ := extraction_forall_of_eventually fun m =>
    (eventually_all_finite (hf m)).mpr (fun i _ => (h i m).and (h i (m + 1)))
  refine ⟨s, hs, fun i => ?_⟩
  have h₀ : ∀ᶠ n in atTop,
      P.real {ω | tolerance n ≤ dist (X i (s n) ω) (Y i n ω)} ≤ tolerance n :=
    (eventually_ge_atTop (e i)).mono fun n hn => (ht n i hn).1
  have h₁ : ∀ᶠ n in atTop,
      P.real {ω | tolerance (n + 1) ≤ dist (X i (s n) ω) (Y i (n + 1) ω)} ≤ tolerance n := by
    filter_upwards [eventually_ge_atTop (e i)] with n hn
    refine (ht n i hn).2.trans ?_
    unfold tolerance
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) (by norm_num)
  filter_upwards [ae_of_bound h₀, ae_of_bound h₁] with ω hx hy
  apply approximate_limit
  filter_upwards [hx, hy] with n hn hn'
  exact ⟨(not_le.mp hn).le, (not_le.mp hn').le⟩

end UniqueCFT.Coupling

end
