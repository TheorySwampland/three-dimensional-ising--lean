module

public import IsingI.Harnack.Basic
import NonGaussianQFT.Annulus.Loss
import Mathlib.Algebra.QuadraticDiscriminant

/-! The first and second moments of a weighted number of sites in a
complete source component, in a fixed finite lattice graph. -/

@[expose] public section
noncomputable section
namespace IsingI.Harnack

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid

variable {T : Finset Site} {a b i j : Site}

private theorem pair_visit (ha : a ∈ T) (hb : b ∈ T) (hi : i ∈ T) (hj : j ∈ T) :
    source T a b (fun K => visits i K * visits j K) ≤
      G T a i * G T i j * G T j b + G T a j * G T j i * G T i b := by
  have he (x : Site) (hx : x ∈ T) (K : Finset ↥T) :
      x ∈ K.map (Function.Embedding.subtype _) ↔ (⟨x, hx⟩ : ↥T) ∈ K :=
    Finset.mem_map' _ (a := (⟨x, hx⟩ : ↥T))
  rw [source_of_mem ha hb, G_of_mem ha hi, G_of_mem hi hj, G_of_mem hj hb,
    G_of_mem ha hj, G_of_mem hj hi, G_of_mem hi hb]
  simpa only [visits, he i hi, he j hj, ite_mul, one_mul, zero_mul, ite_and,
    RandomCurrent.Graph.corrIn, Finset.mem_univ, and_self, ite_true] using
      (graph T).sourced_visitTwo_le Finset.univ ⟨a, ha⟩ ⟨b, hb⟩ ⟨i, hi⟩ ⟨j, hj⟩

private theorem cauchy (T : Finset Site) (a b : Site) (f : Obs) :
    source T a b f ^ 2 ≤ G T a b * source T a b (fun K => f K ^ 2) := by
  have hpoly (t : ℝ) :
      0 ≤ G T a b * (t*t) + (2 * source T a b f) * t + source T a b (fun K => f K ^ 2) := by
    have h : 0 ≤ source T a b (fun K => t*t*1 + 2*t*f K + f K ^ 2) := by
      apply source_nonneg
      intro K
      linarith only [sq_nonneg (t + f K)]
    rw [source_add, source_add, source_const_mul, source_one, source_const_mul] at h
    linarith only [h]
  have h := discrim_le_zero hpoly
  unfold discrim at h
  linarith only [h]

/-- Weighted two-visit estimate. The two possible visit orders have
equal sums after transposing the ordered pair of marked sites. -/
theorem visit_bound (ha : a ∈ T) (hb : b ∈ T) {F : Finset Site}
    (hF : F ⊆ T) {w : Site → ℝ} (hw : ∀ i ∈ F, 0 ≤ w i) :
    (∑ i ∈ F, w i * G T a i * G T i b)^2 ≤
      2 * G T a b * ∑ i ∈ F, ∑ j ∈ F, w i * w j * G T a i * G T i j * G T j b := by
  let f (K : Finset Site) := ∑ i ∈ F, w i * visits i K
  let B (i j : Site) := w i * w j * G T a i * G T i j * G T j b
  have h₁ : source T a b f = ∑ i ∈ F, w i * G T a i * G T i b := by
    unfold f
    rw [source_sum T a b F (fun i K => w i * visits i K)]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [source_const_mul, source_visits ha hb (hF hi), mul_assoc]
  have h₂ : source T a b (fun K => f K ^ 2) ≤ 2 * ∑ i ∈ F, ∑ j ∈ F, B i j := by
    let H (i j : Site) (K : Finset Site) := w i * w j * (visits i K * visits j K)
    have he (K : Finset Site) : f K ^ 2 = ∑ i ∈ F, ∑ j ∈ F, H i j K := by
      unfold f
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        mul_mul_mul_comm _ _ _ _
    simp_rw [he]
    rw [source_sum T a b F (fun i K => ∑ j ∈ F, H i j K)]
    calc
      _ ≤ ∑ i ∈ F, ∑ j ∈ F, (B i j + B j i) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [source_sum T a b F (H i)]
        refine Finset.sum_le_sum fun j hj => ?_
        dsimp only [H]
        rw [source_const_mul]
        refine (mul_le_mul_of_nonneg_left (pair_visit ha hb (hF hi) (hF hj))
          (mul_nonneg (hw i hi) (hw j hj))).trans_eq ?_
        unfold B
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun i j => B j i), two_mul]
  rw [← h₁]
  exact (cauchy T a b f).trans ((mul_le_mul_of_nonneg_left h₂ (G_nonneg T a b)).trans_eq
    (by unfold B; ring))

end IsingI.Harnack
end
