module

public import IsingI.Magnetic.Scale
public import IsingI.Wall.Grid
import NonGaussianQFT.Grid.Limit

/-! The source-weighted, mixed bubble on a finite free domain.
Its long-distance part retains one full copy of the truncated response. -/

@[expose] public section
noncomputable section
namespace IsingI.Magnetic

open ConstructiveQFT.Model.Ising3D.ScalingLimit RandomCurrent Record

section Covariance

/-- Positivity of the covariance holds even for signed external fields. -/
theorem covariance_nonneg {V : Type*} [Fintype V] {J : V → V → ℝ}
    (hJ : ∀ i j, 0 ≤ J i j) (H : V → ℝ) (i j : V) :
    0 ≤ DSS.correlation J H i j - DSS.mean J H i * DSS.mean J H j := by
  rw [DSS.covariance_identity]
  have h : 0 ≤ 1 - DSS.mean J H j ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr (DSS.mean_lt_one J H j).le)
      (sub_nonneg.mpr (DSS.neg_one_lt_mean J H j).le)]
  exact div_nonneg (mul_nonneg h (sub_nonneg.mpr (DSS.pinMean_mono J hJ H j i))) (by norm_num)

variable {D : Finset Site} (f : ↥D → ℝ) (h : ℝ)

theorem grid_cov_nonneg (i j : ↥D) : 0 ≤ (Grid.graph D).fieldCov f h i j := by
  rw [Graph.fieldCov, ← Wall.J_eq]
  exact covariance_nonneg (Wall.J_nonneg D) _ _ _

theorem grid_cov_le (i j : ↥D) :
    (Grid.graph D).fieldCov f h i j ≤ (Grid.graph D).corr Finset.univ i j := by
  rw [Graph.fieldCov, ← Wall.J_eq]
  refine (DSS.covariance_le_zero_field _ (Wall.J_nonneg D) _ _ _).trans_eq ?_
  rw [Wall.correlation_eq, Grid.G_of_mem i.property j.property]

theorem grid_corr_le (ν : CriticalState) (i j : ↥D) :
    (Grid.graph D).corr Finset.univ i j ≤ spinCorrelation ν (j.val - i.val) := by
  have h' := Grid.G_le_spinCorrelation ν D i.val j.val
  rwa [Grid.G_of_mem i.property j.property] at h'

theorem grid_mean_nonneg (hf : ∀ i, 0 ≤ f i) (hh : 0 ≤ h) :
    0 ≤ (Grid.graph D).fieldMean f h := by
  rw [Graph.fieldMean, ← Wall.J_eq]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hf i)
    (DSS.mean_nonneg _ (Wall.J_nonneg D) _ (fun j => mul_nonneg hh (hf j)) i)

end Covariance

section Kernel
variable {V : Type} [Fintype V] (f : V → ℝ) (G F : V → V → ℝ)

/-- The linear response before division by the source mass. -/
def response (f : V → ℝ) (F : V → V → ℝ) : ℝ := bilinearSum Finset.univ f F

/-- Mixed bubble with one factor still at nonzero field. -/
def mixedBubble (f : V → ℝ) (G F : V → V → ℝ) : ℝ :=
  ∑ i, ∑ j, f i * f j * G i j * F i j

theorem response_nonneg (hf : ∀ i, 0 ≤ f i) (hF : ∀ i j, 0 ≤ F i j) : 0 ≤ response f F :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hf i) (hf j)) (hF i j)

theorem mixedBubble_nonneg (hf : ∀ i, 0 ≤ f i) (hG : ∀ i j, 0 ≤ G i j)
    (hF : ∀ i j, 0 ≤ F i j) : 0 ≤ mixedBubble f G F :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (hf i) (hf j)) (hG i j)) (hF i j)

/-- Weighted Jensen inequality for the row response. -/
theorem response_sq_le (hf : ∀ i, 0 ≤ f i) :
    response f F ^ 2 ≤ (∑ i, f i) * ∑ i, f i * (∑ j, f j * F i j) ^ 2 := by
  have he : response f F = ∑ i, f i * ∑ j, f j * F i j := by
    simp only [response, bilinearSum, Finset.mul_sum, mul_assoc]
  rw [he]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => hf i)
    (fun i _ => mul_nonneg (hf i) (sq_nonneg _)) ?_
  intro i _
  exact le_of_eq (by ring)

end Kernel

section Split
variable (ν : CriticalState) {D : Finset Site} (f : ↥D → ℝ) (G F : ↥D → ↥D → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hf' : ∀ i, f i ≤ 1)
    (hF : ∀ i j, 0 ≤ F i j) (hFG : ∀ i j, F i j ≤ G i j)
    (hG : ∀ i j, G i j ≤ spinCorrelation ν (j.val - i.val))

include hf hf' hF hFG hG

private theorem row_le (L : ℕ) (i : ↥D) :
    (∑ j, f j * G i j * F i j) ≤ bubble ν L +
      axialCorrelation ν (L+1) * (∑ j, f j * F i j) := by
  let z (j : ↥D) := j.val - i.val
  have hz : Function.Injective z := fun _ _ h => Subtype.ext (sub_left_inj.mp h)
  let p (j : ↥D) := z j ∈ box L
  have hq : 0 ≤ axialCorrelation ν (L+1) := ν.spinCorrelation_nonneg _
  have hnear : (∑ j, if p j then spinCorrelation ν (z j) ^ 2 else 0) ≤ bubble ν L := by
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_injOn z hz.injOn _ (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hj).2
  refine le_trans ?_ (add_le_add_left hnear _)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hj : p j
  · rw [ite_eq_left hj]
    apply le_add_of_le_of_nonneg _ (mul_nonneg hq (mul_nonneg (hf j) (hF i j)))
    rw [sq]
    have h₁ := (mul_le_of_le_one_left ((hF i j).trans (hFG i j)) (hf' j)).trans (hG i j)
    exact mul_le_mul h₁ ((hFG i j).trans (hG i j)) (hF i j) (ν.spinCorrelation_nonneg _)
  · rw [ite_eq_right hj, zero_add, mul_left_comm, ← mul_assoc]
    have hdist : L + 1 ≤ latticeRadius (z j) :=
      Nat.lt_of_not_ge (fun h => hj (mem_box_iff_latticeRadius_le.mpr h))
    have hfar := (hG i j).trans ((ν.selectionMMS.upper _).trans (ν.selectionMMS.antitone hdist))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfar (hf j)) (hF i j)

/-- Splitting rows by displacement gives an estimate independent of the source diameter. -/
theorem mixedBubble_le (L : ℕ) :
    mixedBubble f G F ≤ (∑ i, f i) * bubble ν L + axialCorrelation ν (L+1) * response f F := by
  calc
    _ = ∑ i, f i * ∑ j, f j * G i j * F i j := by
      simp only [mixedBubble, Finset.mul_sum, mul_assoc]
    _ ≤ ∑ i, f i * (bubble ν L + axialCorrelation ν (L+1) * ∑ j, f j * F i j) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (row_le ν f G F hf hf' hF hFG hG L i) (hf i)
    _ = _ := by
      simp only [response, bilinearSum, mul_add, Finset.sum_add_distrib, Finset.sum_mul,
        Finset.mul_sum, mul_assoc, mul_left_comm (f _) (axialCorrelation _ _)]

end Split

end IsingI.Magnetic
end
