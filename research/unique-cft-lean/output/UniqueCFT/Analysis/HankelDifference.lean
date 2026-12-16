module

public import UniqueCFT.Analysis.RadialAverageIntegral
public import UniqueCFT.Analysis.PlanePositive

/-! Taking one time difference on each side of the reflection plane gives
an integrable transverse kernel. Its zero spatial frequency is nonnegative. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Set Real MeasureTheory Filter
open scoped Topology

variable {K : ℝ → ℝ}

private theorem RadialRP.quadratic (h : RadialRP K) {ι : Type} [Fintype ι]
    (t : ι → ℝ) (z : ι → ℂ) (a : ι → ℝ) (ht : ∀ i, 0 < t i) :
    0 ≤ ∑ i, ∑ j, a i * a j * radialSlice K (t i + t j) (z i - z j) := by
  let e := (Fintype.equivFin ι).symm
  have hq := h _ (t ∘ e) (z ∘ e) (a ∘ e) (fun i => ht (e i))
  refine le_of_le_of_eq hq ?_
  rw [← e.sum_comp (fun i => ∑ j, a i * a j * radialSlice K (t i + t j) (z i - z j))]
  exact Finset.sum_congr rfl fun i _ => e.sum_comp
    (fun j => a (e i) * a j * radialSlice K (t (e i) + t j) (z (e i) - z j))

/-- One forward time difference on both sides of the reflection plane. -/
def radialSecondDiff (K : ℝ → ℝ) (b t : ℝ) (z : ℂ) : ℝ :=
  (radialSlice K t z - radialSlice K (t+b) z) -
    (radialSlice K (t+b) z - radialSlice K (t+b+b) z)

theorem RadialRP.second_diff (h : RadialRP K) {b : ℝ} (hb : 0 < b)
    {ι : Type} [Fintype ι] (t : ι → ℝ) (z : ι → ℂ) (a : ι → ℝ) (ht : ∀ i, 0 < t i) :
    0 ≤ ∑ i, ∑ j, a i * a j * radialSecondDiff K b (t i + t j) (z i - z j) := by
  let T : ι × Bool → ℝ := fun p => if p.2 then t p.1 + b else t p.1
  let A : ι × Bool → ℝ := fun p => if p.2 then -(a p.1) else a p.1
  have hT : ∀ p, 0 < T p := fun p => by
    unfold T
    split
    · exact add_pos (ht _) hb
    · exact ht _
  refine le_of_le_of_eq (h.quadratic T (fun p => z p.1) A hT) ?_
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fintype.sum_bool, T, A, ite_true, Bool.false_eq_true, ite_false,
    radialSecondDiff, add_assoc, add_left_comm b (t j), add_comm b (t j)]
  ring

/-- Every time quadratic form of the two-sided difference is a positive
definite translation kernel in the transverse plane. -/
theorem RadialRP.plane_positive (h : RadialRP K) {b : ℝ} (hb : 0 < b) {n : ℕ}
    (t a : Fin n → ℝ) (ht : ∀ i, 0 < t i) :
    PlanePositive (fun z => ∑ i, ∑ j, a i * a j * radialSecondDiff K b (t i + t j) z) := by
  intro m z r
  refine le_of_le_of_eq (h.second_diff hb (ι := Fin m × Fin n)
    (fun p => t p.2) (fun p => z p.1) (fun p => r p.1 * a p.2) (fun p => ht p.2)) ?_
  simp only [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => ?_
  ring

theorem continuous_radialSecondDiff (hc : ContinuousOn K (Ioi 0)) {b t : ℝ}
    (hb : 0 < b) (ht : 0 < t) : Continuous (radialSecondDiff K b t) :=
  let c := continuous_radialSlice hc (add_pos ht hb)
  ((continuous_radialSlice hc ht).sub c).sub
    (c.sub (continuous_radialSlice hc (add_pos (add_pos ht hb) hb)))

theorem integrable_radialSecondDiff (hc : ContinuousOn K (Ioi 0))
    (hm : AntitoneOn K (Ioi 0)) (hz : Tendsto K atTop (𝓝 0)) {b t : ℝ}
    (hb : 0 < b) (ht : 0 < t) : Integrable (radialSecondDiff K b t) volume :=
  (integrable_radialSlice_sub hc hm hz ht (lt_add_of_pos_right t hb)).sub
    (integrable_radialSlice_sub hc hm hz (add_pos ht hb) (lt_add_of_pos_right _ hb))

/-- Two adjacent increments of an antiderivative, with the sign of its
negative second derivative. -/
def adjacentDifference (f : ℝ → ℝ) (b t : ℝ) : ℝ :=
  (∫ u in t..t+b, f u) - (∫ u in t+b..t+b+b, f u)

theorem integral_radialSecondDiff (hc : ContinuousOn K (Ioi 0))
    (hm : AntitoneOn K (Ioi 0)) (hz : Tendsto K atTop (𝓝 0)) {b t : ℝ}
    (hb : 0 < b) (ht : 0 < t) :
    (∫ z, radialSecondDiff K b t z) = 2 * π * adjacentDifference (fun x => x * K x) b t := by
  unfold radialSecondDiff adjacentDifference
  have h₁ := lt_add_of_pos_right t hb
  have h₂ := lt_add_of_pos_right (t+b) hb
  rw [integral_sub (integrable_radialSlice_sub hc hm hz ht h₁)
        (integrable_radialSlice_sub hc hm hz (add_pos ht hb) h₂),
      integral_radialSlice_sub hc hm hz ht h₁.le,
      integral_radialSlice_sub hc hm hz (add_pos ht hb) h₂.le, mul_sub]

/-- Finite-difference positivity before differentiating the radial moment. -/
theorem RadialRP.adjacent_difference_positive (h : RadialRP K)
    (hc : ContinuousOn K (Ioi 0)) (hm : AntitoneOn K (Ioi 0)) (hz : Tendsto K atTop (𝓝 0))
    {b : ℝ} (hb : 0 < b) : HankelPositive (adjacentDifference (fun x => x * K x) b) := by
  intro n t a ht
  let f := fun (i j : Fin n) (z : ℂ) => a i * a j * radialSecondDiff K b (t i + t j) z
  have hc' (i j) : Continuous (f i j) :=
    continuous_const.mul (continuous_radialSecondDiff hc hb (add_pos (ht i) (ht j)))
  have hi (i j) : Integrable (f i j) volume :=
    (integrable_radialSecondDiff hc hm hz hb (add_pos (ht i) (ht j))).const_mul _
  have hi' (i) : Integrable (fun z => ∑ j, f i j z) volume :=
    integrable_finsetSum _ fun j _ => hi i j
  have hp : 0 ≤ ∫ z, ∑ i, ∑ j, f i j z :=
    (h.plane_positive hb t a ht).integral_nonneg
      (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => hc' i j)
      (integrable_finsetSum _ fun i _ => hi' i)
  apply nonneg_of_mul_nonneg_right _ (mul_pos two_pos pi_pos)
  refine hp.trans_eq ?_
  rw [integral_finsetSum _ (fun i _ => hi' i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [f]
  rw [integral_const_mul, integral_radialSecondDiff hc hm hz hb (add_pos (ht i) (ht j)),
    mul_left_comm]

end UniqueCFT
end
