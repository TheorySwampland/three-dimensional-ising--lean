module

public import IsingI.Harnack.Visit

/-! Weighted and unweighted consequences of the two-visit estimate.
The first will be used with a barrier charge and the second with counting
measure on an entire distant observation window. -/

@[expose] public section
noncomputable section
namespace IsingI.Harnack

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid

variable {T F : Finset Site} {a b : Site} {c p : ℝ}

/-- Exchange the final legs for upper and lower bounds on the window. -/
theorem weighted (ha : a ∈ T) (hb : b ∈ T) (hF : F ⊆ T)
    {w : Site → ℝ} (hw : ∀ i ∈ F, 0 ≤ w i) (hc : 0 < c) (hp : 0 < p)
    (hl : ∀ i ∈ F, c * p ≤ G T i b) (hu : ∀ i ∈ F, G T i b ≤ 27 * p) :
    (c*p * ∑ i ∈ F, w i * G T a i)^2 ≤
      2 * G T a b * (27*p) * ∑ i ∈ F, ∑ j ∈ F, w i * w j * G T a i * G T i j := by
  have h₁ : c*p * (∑ i ∈ F, w i * G T a i) ≤ ∑ i ∈ F, w i * G T a i * G T i b := by
    rw [mul_comm, Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (hl i hi) (mul_nonneg (hw i hi) (G_nonneg T a i))
  have hn : 0 ≤ c*p * (∑ i ∈ F, w i * G T a i) := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (G_nonneg T a i))
  refine (pow_le_pow_left₀ hn h₁ 2).trans ((visit_bound ha hb hF hw).trans ?_)
  rw [mul_assoc (2 * G T a b), mul_comm (27*p), Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_)
    (mul_nonneg (by norm_num) (G_nonneg T a b))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hu j hj) ?_
  exact mul_nonneg (mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (G_nonneg T a i))
    (G_nonneg T i j)

/-- Summing with counting measure replaces a second-order visit sum by
the row bound times the *first* power of the mass. -/
theorem average (ha : a ∈ T) (hb : b ∈ T) (hF : F ⊆ T) (hc : 0 < c) (hp : 0 < p)
    (hl : ∀ i ∈ F, c * p ≤ G T i b) (hu : ∀ i ∈ F, G T i b ≤ 27 * p)
    {N : ℝ} (hN : 0 ≤ N) (hrow : ∀ i ∈ F, (∑ j ∈ F, G T i j) ≤ N * p) :
    c^2 * (∑ i ∈ F, G T a i) ≤ 54 * G T a b * N := by
  have h := weighted ha hb hF (w := fun _ => 1) (fun _ _ => zero_le_one) hc hp hl hu
  simp only [one_mul] at h
  let S := ∑ i ∈ F, G T a i
  have h₀ := G_nonneg T a b
  have hm : (∑ i ∈ F, ∑ j ∈ F, G T a i * G T i j) ≤ S * (N*p) := by
    unfold S
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hrow i hi) (G_nonneg T a i)
  have h' : (c*p * S)^2 ≤ 2 * G T a b * (27*p) * (S * (N*p)) :=
    h.trans (mul_le_mul_of_nonneg_left hm (by positivity))
  change c^2 * S ≤ _
  rcases le_or_gt S 0 with hs | hs
  · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) hs).trans (by positivity)
  · apply (mul_le_mul_iff_left₀ (show 0 < p^2 * S by positivity)).mp
    linarith only [h']

end IsingI.Harnack
end
