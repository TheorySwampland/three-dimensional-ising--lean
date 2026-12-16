module

public import IsingI.PositiveCurrent.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Averaging zero-field anti-bubble inequalities on the random remaining
domain. Both estimates allow zero weights and zero deficits. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph

private theorem weighted_cauchy {Ω : Type} [Fintype Ω] (w X Y Z : Ω → ℝ)
    (hw : ∀ D, 0 ≤ w D) (hY : ∀ D, 0 ≤ Y D) (hZ : ∀ D, 0 ≤ Z D)
    (hb : ∀ D, X D ^ 2 ≤ Y D * Z D) :
    (∑ D, w D * X D)^2 ≤ (∑ D, w D * Y D) * ∑ D, w D * Z D := by
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun D _ => mul_nonneg (hw D) (hY D)) (fun D _ => mul_nonneg (hw D) (hZ D)) ?_
  intro D _
  rw [mul_pow, mul_mul_mul_comm (w D) (Y D), ← sq]
  exact mul_le_mul_of_nonneg_left (hb D) (sq_nonneg _)

private theorem weighted_jensen {Ω : Type} [Fintype Ω] (w : Ω → ℝ)
    (hw : ∀ D, 0 ≤ w D) (hw1 : ∑ D, w D = 1) (X : Ω → ℝ) :
    (∑ D, w D * X D)^2 ≤ ∑ D, w D * X D ^ 2 := by
  simpa only [mul_one, hw1] using weighted_cauchy w X (fun D => X D ^ 2) (fun _ => 1)
    hw (fun _ => sq_nonneg _) (fun _ => zero_le_one) (fun _ => by rw [mul_one])

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

private theorem domain_corr_bounds (g : Graph V E) (D : Finset V) (i j : V) :
    0 ≤ g.domainCorr i j D ∧ g.domainCorr i j D ≤ g.corr Finset.univ i j := by
  unfold domainCorr
  split
  · exact ⟨g.corr_nonneg _ _ _, g.corr_mono (Finset.subset_univ D) i j⟩
  · exact ⟨le_rfl, g.corr_nonneg _ _ _⟩

/-- The covariance identity after summation against one column of the source. -/
private theorem weighted_row (g : Graph V E) (f : V → ℝ) (h : ℝ) (w : Finset V → ℝ)
    (hcov : ∀ i j, ∑ D, w D * g.domainCorr i j D = g.fieldCov f h i j) (i : V) :
    (∑ j, f j * g.fieldCov f h i j) =
      ∑ D, w D * ∑ j, f j * g.domainCorr i j D := by
  simp only [← hcov, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun D _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

/-- The second kernel in the bubble remains averaged. Only the first one
is replaced by its full-domain upper bound. -/
private theorem weighted_bubble_le (g : Graph V E) (f a : V → ℝ) (h : ℝ)
    (ha : ∀ i, 0 ≤ a i) (w : Finset V → ℝ) (hw : ∀ D, 0 ≤ w D)
    (hcov : ∀ i j, ∑ D, w D * g.domainCorr i j D = g.fieldCov f h i j) :
    (∑ D, w D * ∑ i, ∑ j, a i * a j * g.domainCorr i j D ^ 2) ≤
      ∑ i, ∑ j, a i * a j * g.corr Finset.univ i j * g.fieldCov f h i j := by
  simp only [← hcov, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun D _ => ?_
  obtain ⟨h₁, h₂⟩ := domain_corr_bounds g D i j
  calc
    _ ≤ w D * (a i * a j * (g.corr Finset.univ i j * g.domainCorr i j D)) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h₂ h₁) (mul_nonneg (ha i) (ha j))) (hw D)
    _ = _ := by ring

/-- The field anti-bubble estimate follows from the zero-field estimate on
each residual domain, its covariance average, and the four-mark count. -/
theorem fieldAntiBubble_of_domain (g : Graph V E) (f a : V → ℝ) (h : ℝ)
    (hf : ∀ i, 0 ≤ f i) (ha : ∀ i, 0 ≤ a i) (hh : 0 ≤ h)
    (w : Finset V → ℝ) (hw : ∀ D, 0 ≤ w D) (hw1 : ∑ D, w D = 1)
    (hcov : ∀ i j, ∑ D, w D * g.domainCorr i j D = g.fieldCov f h i j)
    (hd : ∀ D, 0 ≤ g.domainDeficit f D)
    (hgap : h^3 / 3 * (∑ D, w D * g.domainDeficit f D) ≤
      g.fieldMean f h - h * bilinearSum Finset.univ f (g.fieldCov f h))
    (hb : ∀ D, (∑ i, a i * (∑ j, f j * g.domainCorr i j D)^2)^2 ≤
      9 * g.domainDeficit f D * (∑ i, ∑ j, a i * a j * g.domainCorr i j D ^ 2)) :
    h^3 / 27 * (∑ i, a i * (∑ j, f j * g.fieldCov f h i j)^2)^2 ≤
      (g.fieldMean f h - h * bilinearSum Finset.univ f (g.fieldCov f h)) *
        (∑ i, ∑ j, a i * a j * g.corr Finset.univ i j * g.fieldCov f h i j) := by
  let X (D : Finset V) := ∑ i, a i * (∑ j, f j * g.domainCorr i j D)^2
  let B (D : Finset V) := ∑ i, ∑ j, a i * a j * g.domainCorr i j D ^ 2
  let T := ∑ i, a i * (∑ j, f j * g.fieldCov f h i j)^2
  have hB (D) : 0 ≤ B D := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (ha i) (ha j)) (sq_nonneg _)
  have hT : 0 ≤ T := by
    refine Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (pow_nonneg ?_ _)
    rw [weighted_row g f h w hcov i]
    exact Finset.sum_nonneg fun D _ => mul_nonneg (hw D) (Finset.sum_nonneg fun j _ =>
      mul_nonneg (hf j) (domain_corr_bounds g D i j).1)
  have hJ : T ≤ ∑ D, w D * X D := by
    unfold T X
    simp only [weighted_row g f h w hcov, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun D i =>
      w D * (a i * (∑ j, f j * g.domainCorr i j D)^2))]
    refine Finset.sum_le_sum fun i _ => ?_
    have hj := weighted_jensen w hw hw1 (fun D => ∑ j, f j * g.domainCorr i j D)
    simp only [Finset.mul_sum] at hj
    refine (mul_le_mul_of_nonneg_left hj (ha i)).trans_eq ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun D _ => mul_left_comm _ _ _
  have hCS := weighted_cauchy w X (fun D => 9 * g.domainDeficit f D) B hw
    (fun D => mul_nonneg (by norm_num) (hd D)) hB hb
  have hmass := Finset.sum_nonneg (s := Finset.univ)
    (fun D _ => mul_nonneg (hw D) (hd D))
  have havg := Finset.sum_nonneg (s := Finset.univ)
    (fun D _ => mul_nonneg (hw D) (hB D))
  have hfactor : (∑ D, w D * (9 * g.domainDeficit f D)) =
      9 * ∑ D, w D * g.domainDeficit f D := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun D _ => mul_left_comm _ _ _
  calc
    h^3 / 27 * T^2 ≤ h^3 / 27 * ((∑ D, w D * (9 * g.domainDeficit f D)) *
        ∑ D, w D * B D) :=
      mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hT hJ 2).trans hCS) (by positivity)
    _ = (h^3 / 3 * (∑ D, w D * g.domainDeficit f D)) * ∑ D, w D * B D := by
      rw [hfactor]
      ring
    _ ≤ _ := mul_le_mul hgap (weighted_bubble_le g f a h ha w hw hcov) havg
      (le_trans (mul_nonneg (by positivity) hmass) hgap)

end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph
end
