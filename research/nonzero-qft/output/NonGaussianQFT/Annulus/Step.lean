module

public import NonGaussianQFT.Annulus.Basic
public import NonGaussianQFT.Grid.SourceObs

/-! Independent marks for a single annulus and the corresponding avoidance weights. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

open Grid

variable (ν : CriticalState) (x : Site) (r : ℕ)

/-- The shell count is a finite linear combination of visit indicators. -/
theorem count_eq_sum_visits (K : Finset Site) :
    count ν x r K = ∑ w ∈ sites x r, weight ν x r w * visits w K := by
  unfold count
  apply Finset.sum_congr_of_eq_on_inter
  · exact fun _ _ hw => weight_zero_of_notMem hw
  · intro w _ hw
    simp [visits, hw]
  · intro w hw _
    simp [visits, hw]

theorem count_local : LocalObs (count ν x r) := by
  have he : count ν x r = fun K => ∑ w ∈ sites x r, weight ν x r w * visits w K :=
    funext (count_eq_sum_visits ν x r)
  rw [he]
  exact LocalObs.sum _ (fun w K => weight ν x r w * visits w K) fun w _ =>
    (LocalObs.visits w).const_mul _

theorem score_local : LocalObs (score ν x r) :=
  (count_local ν x r).comp (min 1)

/-- A single independent site is left unmarked with probability
`exp (-weight ν x r w)`. -/
def siteMark (w : Site) : Mark :=
  Mark.mix (Real.exp (-weight ν x r w)) (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (weight_nonneg _ _ _ _)))
    (.fixed ∅) (.fixed {w})

private theorem siteMark_keep (w : Site) (K : Finset Site) :
    (siteMark ν x r w).keep K = Real.exp (-(weight ν x r w * visits w K)) := by
  by_cases hw : w ∈ K <;> simp [siteMark, Mark.keep, visits, hw]

/-- Combine independent site decisions. Each site appears just once in the
list used to construct a step. -/
def independentMarks : List Site → Mark
  | [] => .fixed ∅
  | w :: ws => (siteMark ν x r w).union (independentMarks ws)

private theorem independentMarks_support (ws : List Site) :
    (independentMarks ν x r ws).support = ws.toFinset := by
  induction ws with
  | nil => simp [independentMarks, Mark.support]
  | cons w ws ih =>
    rw [independentMarks, Mark.support_union, ih]
    simp [siteMark, Mark.support]

private theorem independentMarks_keep (K : Finset Site) (ws : List Site) (h : ws.Nodup) :
    (independentMarks ν x r ws).keep K =
      Real.exp (-(∑ w ∈ ws.toFinset, weight ν x r w * visits w K)) := by
  induction ws with
  | nil => simp [independentMarks, Mark.keep]
  | cons w ws ih =>
    obtain ⟨hw, hws⟩ := List.nodup_cons.mp h
    rw [independentMarks, Mark.keep_union, siteMark_keep, ih hws, List.toFinset_cons,
      Finset.sum_insert (mt List.mem_toFinset.mp hw), neg_add, Real.exp_add]

/-- At one shell use no marks with probability one half. In the other half
of the experiment, mark the sites independently with the specified intensities. -/
def step : Mark :=
  Mark.mix (1 / 2) (by norm_num) (by norm_num) (.fixed ∅)
    (independentMarks ν x r (sites x r).toList)

theorem step_support : (step ν x r).support ⊆ sites x r := by
  simp [step, Mark.support, independentMarks_support]

/-- The exact avoidance probability contains a fixed one-half reserve from
the outcome with no marks. -/
theorem step_keep (K : Finset Site) :
    (step ν x r).keep K = (1 + Real.exp (-(count ν x r K))) / 2 := by
  have h := independentMarks_keep ν x r K (sites x r).toList (Finset.nodup_toList _)
  rw [Finset.toList_toFinset, ← count_eq_sum_visits] at h
  unfold Mark.keep at h
  rw [step, Mark.keep, Mark.avg_mix, Mark.avg_fixed, h]
  simp only [Finset.disjoint_empty_right, ite_true]
  ring

theorem step_keep_local : LocalObs (step ν x r).keep := by
  rw [show (step ν x r).keep = fun K => (1 + Real.exp (-(count ν x r K))) / 2 from
    funext (step_keep ν x r)]
  exact (count_local ν x r).comp (fun u => (1 + Real.exp (-u)) / 2)

/-- A finite mark experiment charges a cost according to its one-point
inclusion probabilities. No condition on the sign of the cost is needed. -/
theorem Mark.charge_eq_sum (a : Mark) {S : Finset Site} (hs : a.support ⊆ S) (f : Site → ℝ) :
    a.charge f = ∑ w ∈ S, (1 - a.keep {w}) * f w := by
  induction a with
  | fixed W =>
    change W ⊆ S at hs
    change (∑ w ∈ W, f w) = _
    apply Finset.sum_congr_of_eq_on_inter
    · exact fun w hw h => (h (hs hw)).elim
    · intro w _ hw
      simp [Mark.keep, hw]
    · intro w hw _
      simp [Mark.keep, hw]
  | mix p hp hp' a b ha hb =>
    obtain ⟨has, hbs⟩ := Finset.union_subset_iff.mp hs
    change p * a.charge f + (1 - p) * b.charge f = _
    rw [ha has, hb hbs, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w _
    simp only [Mark.keep, Mark.avg_mix]
    ring

/-- Exact expected cost of the marks in one shell. -/
theorem step_charge (f : Site → ℝ) :
    (step ν x r).charge f =
      (∑ w ∈ sites x r, (1 - Real.exp (-weight ν x r w)) * f w) / 2 := by
  rw [Mark.charge_eq_sum _ (step_support ν x r), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro w _
  rw [step_keep, count, Finset.sum_singleton]
  ring

theorem step_charge_le_half (f : Site → ℝ) (hf : ∀ w, 0 ≤ f w) :
    (step ν x r).charge f ≤ (∑ w ∈ sites x r, weight ν x r w * f w) / 2 := by
  rw [step_charge]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_right ?_ (hf w)
  linarith [Real.add_one_le_exp (-weight ν x r w)]

theorem step_charge_le (f : Site → ℝ) (hf : ∀ w, 0 ≤ f w) :
    (step ν x r).charge f ≤ ∑ w ∈ sites x r, weight ν x r w * f w :=
  (step_charge_le_half ν x r f hf).trans
    (half_le_self (Finset.sum_nonneg fun w _ => mul_nonneg (weight_nonneg _ _ _ _) (hf w)))

theorem half_le_step_keep (K : Finset Site) : (1 : ℝ) / 2 ≤ (step ν x r).keep K := by
  rw [step_keep]
  linarith [(Real.exp_pos (-(count ν x r K))).le]

/-- The clipped count has an exponential bounded by the true avoidance
weight, both below and above the clipping threshold. -/
theorem exp_neg_score_le_step_keep (K : Finset Site) :
    Real.exp (-(score ν x r K)) ≤ (step ν x r).keep K := by
  unfold score
  by_cases h : count ν x r K ≤ 1
  · rw [min_eq_right h, step_keep]
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (count_nonneg ν x r K))]
  · rw [min_eq_left (not_le.mp h).le, Real.exp_neg, ← one_div]
    apply le_trans _ (half_le_step_keep ν x r K)
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])

private theorem exp_neg_le_quadratic {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  rw [Real.exp_neg, ← one_div]
  refine (one_div_le_one_div_of_le (by positivity) (Real.quadratic_le_exp_of_nonneg hu)).trans ?_
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (u ^ 2)]

/-- An attenuated count is controlled by the probability of hitting the
marks and a quadratic correction with coefficient one half. -/
theorem one_sub_step_keep_lower_half (K : Finset Site) (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1) :
    a * count ν x r K ≤ 2 * (1 - (step ν x r).keep K) + (a * count ν x r K) ^ 2 / 2 := by
  have h := count_nonneg ν x r K
  have he : Real.exp (-count ν x r K) ≤ Real.exp (-(a * count ν x r K)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_of_le_one_left h ha'))
  rw [step_keep]
  linarith [exp_neg_le_quadratic (mul_nonneg ha.le h)]

theorem one_sub_step_keep_lower (K : Finset Site) (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1) :
    a * count ν x r K ≤ 2 * (1 - (step ν x r).keep K) + (a * count ν x r K) ^ 2 :=
  (one_sub_step_keep_lower_half ν x r K a ha ha').trans
    (add_le_add_right (half_le_self (sq_nonneg _)) _)

private theorem exp_neg_sub_le {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    Real.exp (-s) - Real.exp (-t) ≤ |s - t| := by
  calc
    _ = Real.exp (-s) * (1 - Real.exp (s - t)) := by
      rw [mul_sub, mul_one, ← Real.exp_add, show -s + (s - t) = -t by ring]
    _ ≤ Real.exp (-s) * |s - t| := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      linarith [Real.add_one_le_exp (s - t), neg_le_abs (s - t)]
    _ ≤ _ := mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs))

/-- Avoidance is one-half Lipschitz as a function of the shell count. -/
theorem abs_step_keep_sub_le_half (ν : CriticalState) (x y : Site) (r : ℕ) (K L : Finset Site) :
    |(step ν x r).keep K - (step ν y r).keep L| ≤ |count ν x r K - count ν y r L| / 2 := by
  rw [step_keep, step_keep, ← sub_div, add_sub_add_left_eq_sub, abs_div,
    abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_, exp_neg_sub_le (count_nonneg _ _ _ _) _⟩)
    (by norm_num)
  have h := exp_neg_sub_le (count_nonneg ν y r L) (count ν x r K)
  rw [abs_sub_comm] at h
  linarith

theorem abs_step_keep_sub_le (ν : CriticalState) (x y : Site) (r : ℕ) (K : Finset Site) :
    |(step ν x r).keep K - (step ν y r).keep K| ≤ |count ν x r K - count ν y r K| :=
  (abs_step_keep_sub_le_half ν x y r K K).trans (half_le_self (abs_nonneg _))

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus
end
