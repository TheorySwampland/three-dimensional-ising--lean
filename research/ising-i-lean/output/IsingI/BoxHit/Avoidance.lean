module

public import IsingI.BoxHit.Charge
import NonGaussianQFT.Annulus.BudgetKeep

/-!
# Averaging the marked comparison

A half-empty marking step avoids the observed set with probability between
the exponentials of minus the clipped count and minus a quarter of it.
The lower bound detects thin prefixes at the box. The upper bound uses the
point tail at the center.
-/

@[expose] public section
noncomputable section
namespace IsingI.BoxHit

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid
open Filter

private theorem step_upper (ν : CriticalState) (x : Site) (r : ℕ) (A : Finset Site) :
    (step ν x r).keep A ≤ Real.exp (-(score ν x r A) / 4) := by
  let u := score ν x r A
  have hu : 0 ≤ u := score_nonneg _ _ _ _
  have hu' : u ≤ 1 := score_le_one _ _ _ _
  have he : Real.exp (-(count ν x r A)) ≤ 1 - u / 2 := by
    calc
      _ ≤ Real.exp (-u) := Real.exp_le_exp.mpr (neg_le_neg (min_le_right _ _))
      _ ≤ 1 / (u + 1) := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (by positivity) (Real.add_one_le_exp _)
      _ ≤ _ := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [mul_nonneg hu (sub_nonneg.mpr hu')]
  rw [step_keep]
  exact le_trans (by linarith) (Real.add_one_le_exp (-u / 4))

theorem keep_lower (ν : CriticalState) (d t N m : ℕ) (x : Site) (A : Finset Site) :
    Real.exp (-(prefixScore ν d t N m x A)) ≤ (marks ν d t N m x).keep A := by
  induction m with
  | zero => simp [marks_zero, Mark.keep]
  | succ m ih =>
    rw [prefixScore_succ, neg_add, Real.exp_add, marks_succ, Mark.keep_union]
    exact mul_le_mul ih (exp_neg_score_le_step_keep _ _ _ _)
      (Real.exp_pos _).le (Mark.keep_nonneg _ _)

theorem keep_upper (ν : CriticalState) (d t N m : ℕ) (x : Site) (A : Finset Site) :
    (marks ν d t N m x).keep A ≤ Real.exp (-(prefixScore ν d t N m x A) / 4) := by
  induction m with
  | zero => simp [marks_zero, Mark.keep]
  | succ m ih =>
    rw [prefixScore_succ, neg_add, add_div, Real.exp_add, marks_succ, Mark.keep_union]
    exact mul_le_mul ih (step_upper _ _ _ _) (Mark.keep_nonneg _ _) (Real.exp_pos _).le

/-- An indicator of a thin prefix is bounded by the avoidance weight of
any shorter prefix, multiplied by the exponential threshold. -/
theorem thin_le_keep (ν : CriticalState) (d t N k m r : ℕ) (hm : m ≤ k)
    (x : Site) (A : Finset Site) (β : ℝ) :
    (if ¬ Disjoint A (translate x (box r)) ∧
        prefixScore ν d t N k x A < β * (k : ℝ) then (1 : ℝ) else 0) ≤
      Real.exp (β * (k : ℝ)) *
        (if ¬ Disjoint A (translate x (box r)) then (marks ν d t N m x).keep A else 0) := by
  split
  · rename_i h
    rw [ite_eq_left h.1]
    have hp : prefixScore ν d t N m x A ≤ prefixScore ν d t N k x A :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm)
        (fun _ _ _ => score_nonneg _ _ _ _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (keep_lower ν d t N m x A)
      (Real.exp_pos _).le)
    rw [← Real.exp_add, Real.one_le_exp_iff, ← sub_eq_add_neg]
    exact sub_nonneg.mpr (hp.trans h.2.le)
  · exact mul_nonneg (Real.exp_pos _).le
      (by split; exact Mark.keep_nonneg _ _; exact le_rfl)

private theorem attached_keep_box (m : Mark) (n : ℕ) (i : Fin 3) (W : Finset Site) :
    attached n i (fun A => if ¬ Disjoint A W then m.keep A else 0) =
      m.avg (fun P => attached n i (fun A => if ¬ Disjoint A W ∧ Disjoint A P then 1 else 0)) := by
  induction m with
  | fixed P =>
    rw [Mark.avg_fixed]
    congr 1
    funext A
    by_cases h : Disjoint A W <;> simp [Mark.keep, h]
  | mix p hp hp' a b ha hb =>
    have he (A : Finset Site) :
        (if ¬ Disjoint A W then (Mark.mix p hp hp' a b).keep A else 0) =
          p * (if ¬ Disjoint A W then a.keep A else 0) +
          (1 - p) * (if ¬ Disjoint A W then b.keep A else 0) := by
      by_cases h : Disjoint A W <;> simp [Mark.keep, h]
    simp only [he, attached_add, attached_const_mul, ha, hb, Mark.avg_mix]

/-- A fixed ambient volume suffices for every mark-set outcome, since
the experiment has finite support. This preserves the common avoidance
event on the two sides of the deterministic comparison. -/
theorem MarkedBound.average {ν : CriticalState} {r L s : ℕ} {C : ℝ}
    (h : MarkedBound ν r L C) (hs : 0 < s) (hrs : L * r ≤ s)
    {i : Fin 3} {x : Site} (hx : (s : ℤ) ≤ 4 * x i)
    (m : Mark) (hm : ∀ w ∈ m.support, 0 < w i ∧ L * r ≤ latticeRadius (w - x))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, attached n i (fun A =>
      if ¬ Disjoint A (translate x (box r)) then m.keep A else 0) ≤
      C / density ν r * attached n i (fun A => if x ∈ A then m.keep A else 0) +
      C * (density ν s / density ν r) * m.charge (cost ν r x) + ε := by
  have hdet : ∀ᶠ n in atTop, ∀ P ∈ m.support.powerset,
      attached n i (fun A =>
        if ¬ Disjoint A (translate x (box r)) ∧ Disjoint A P then 1 else 0) ≤
        C / density ν r * attached n i (fun A =>
          if x ∈ A ∧ Disjoint A P then 1 else 0) +
        C * (density ν s / density ν r) * (∑ w ∈ P, cost ν r x w) + ε := by
    refine (eventually_all_finset _).mpr fun P hP => ?_
    exact h s hs hrs i x hx P (fun w hw => hm w (Finset.mem_powerset.mp hP hw)) ε hε
  filter_upwards [hdet] with n hn
  rw [attached_keep_box, Mark.attached_keep_avg]
  refine (m.avg_mono fun P hP => hn P (Finset.mem_powerset.mpr hP)).trans_eq ?_
  rw [Mark.avg_add, Mark.avg_const, Mark.avg_add, Mark.avg_const_mul, Mark.avg_const_mul]
  rfl

/-- A common decay rate for the marking cost, the point tail, and the
contribution of the complementary large-score event. -/
def rate (α ρ : ℝ) := max (1 / 2) (max ρ (Real.exp (-α / 4)))

theorem rate_lower (α ρ : ℝ) : 1 / 2 ≤ rate α ρ := le_max_left _ _

theorem rate_pos (α ρ : ℝ) : 0 < rate α ρ :=
  lt_of_lt_of_le (by norm_num) (rate_lower _ _)

theorem rate_lt {α ρ : ℝ} (hα : 0 < α) (hρ : ρ < 1) : rate α ρ < 1 :=
  max_lt (by norm_num) (max_lt hρ (Real.exp_lt_one_iff.mpr (by linarith)))

theorem le_rate (α ρ : ℝ) : ρ ≤ rate α ρ :=
  le_trans (le_max_left _ _) (le_max_right _ _)

private theorem keep_pin_split (ν : CriticalState) (d t N m : ℕ)
    (x : Site) (A : Finset Site) (α ρ : ℝ) :
    (if x ∈ A then (marks ν d t N m x).keep A else 0) ≤
      (if x ∈ A ∧ prefixScore ν d t N m x A < α * (m : ℝ) then (1 : ℝ) else 0) +
      rate α ρ ^ m * (if x ∈ A then (1 : ℝ) else 0) := by
  by_cases hx : x ∈ A
  · simp only [hx, ite_true, true_and, mul_one]
    split
    · exact (Mark.keep_le_one _ _).trans
        (le_add_of_nonneg_right (pow_nonneg (rate_pos _ _).le _))
    · rename_i h
      rw [zero_add]
      calc
        _ ≤ Real.exp (-(prefixScore ν d t N m x A) / 4) := keep_upper _ _ _ _ _ _ _
        _ ≤ Real.exp ((-α / 4) * (m : ℝ)) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ _ := by
          rw [Real.exp_mul_natCast]
          exact pow_le_pow_left₀ (Real.exp_pos _).le
            ((le_max_right _ _).trans (le_max_right _ _)) _
  · simp [hx]

/-- The point tail controls the expected avoidance weight at the pin. -/
theorem exists_pin_keep_bound {ν : CriticalState} {d : ℕ} {α C ρ : ℝ}
    (hd : 2 ≤ d) (hC : 0 < C) (hρ : 0 < ρ)
    (htail : HasPrefixTail ν d α C ρ) :
    ∃ B : ℝ, 0 < B ∧ ∀ t N m : ℕ, 0 < t → m ≤ N →
      ∀ (i : Fin 3) (x : Site), (rad d t N 0 : ℤ) ≤ 4 * x i →
      ∀ᶠ n in atTop, attached n i (fun A =>
        if x ∈ A then (marks ν d t N m x).keep A else 0) ≤
        B * density ν (rad d t N 0) * rate α ρ ^ m := by
  obtain ⟨B, hB, hpin⟩ := exists_pin_le ν
  refine ⟨C+B, by positivity, ?_⟩
  intro t N m ht hm i x hx
  have hs := rad_pos (by omega : 0 < d) ht N 0
  have hq := density_pos ν hs
  have hp := hpin _ hs i x (by omega)
  filter_upwards [htail t N m ht hm i x hx, eventually_subset_box {x}] with n hn hbox
  refine (attached_mono (r := n) (i := i)
    (fun A => keep_pin_split ν d t N m x A α ρ)).trans ?_
  rw [attached_add, attached_const_mul,
    attached_pin (Finset.singleton_subset_iff.mp hbox) (by omega : 0 < x i)]
  apply le_trans (add_le_add
    (hn.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.le (le_rate α ρ) m)
      (mul_nonneg hC.le hq.le)))
    (mul_le_mul_of_nonneg_left ((G_le_spinCorrelation ν _ _ _).trans hp)
      (pow_nonneg (rate_pos _ _).le _)))
  unfold density
  exact le_of_eq (by ring)

end IsingI.BoxHit
end
