module

public import UniqueCFT.Lattice.Erasure.Disintegrate
public import UniqueCFT.Lattice.Erasure.Covariance

/-!
# From individual records to a spin-pair hit estimate

The coefficients of the disintegration are independent of the receiver.
Consequently any uniform hit-to-count comparison on the protected
records transfers to the full finite model. The cost is at most two
provided each signed boundary has arm probability at most one half.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Erasure

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent
open UniqueCFT.Mixing UniqueCFT.Mirror
open IsingI.Harnack (coupling)

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E) (h : V → ℝ) (x : V) (J I K : Finset V) (M : ℝ)

/-- A comparison on every residual graph whose deleted sites avoid K. -/
def RecordBound : Prop :=
  ∀ R : Finset V, Disjoint R K → x ∉ R →
    residualSum g (Finset.univ \ R) (|h| + exitStrength g R) x J ≤
      M * ∑ i ∈ I, residualSum g (Finset.univ \ R) (|h| + exitStrength g R) x {i}

theorem residualSum_zero {D : Finset V} (hx : x ∉ D) (k : V → ℝ) :
    residualSum g D k x J = 0 := by
  refine Finset.sum_eq_zero fun S hs => ?_
  have hn : x ∉ S := fun h => hx (Finset.mem_powerset.mp hs h)
  rw [ite_eq_right hn, mul_zero]

theorem RecordBound.protected {M : ℝ} (hr : RecordBound g h x J I K M) (A : Finset V) :
    protectedHit g h x J A K ≤ M * ∑ i ∈ I, protectedHit g h x {i} A K := by
  simp only [protectedHit_eq]
  conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun R _ => ?_
  rw [← Finset.mul_sum, mul_left_comm]
  by_cases hk : Disjoint R K
  · by_cases hx : x ∈ R
    · have hn : x ∉ Finset.univ \ R := by simp [hx]
      simp only [residualSum_zero g x _ hn, Finset.sum_const_zero, mul_zero, le_refl]
    · exact mul_le_mul_of_nonneg_left (hr R hk hx) (recordWeight_nonneg _ _ _ _ _)
  · simp [recordWeight, hk]

/-- The signed field expansion only chooses pins from the support of h. -/
def ArmBound : Prop :=
  ∀ A : Finset V, (∀ i ∈ A, h i ≠ 0) → fkWiredConnection g Finset.univ A K ≤ 1 / 4

theorem sectorTest_le_count {M : ℝ} (hm : 0 ≤ M) (hr : RecordBound g h x J I K M)
    (ha : ArmBound g h K) :
    sectorTest g h x (reaches g x J) ≤
      2 * M * ∑ i ∈ I, sectorTest g h x (reaches g x {i}) := by
  simp only [windowTest_expand]
  conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun A _ => ?_
  rw [← Finset.mul_sum, mul_left_comm]
  by_cases hA : charge h A = 0
  · simp [hA]
  apply mul_le_mul_of_nonneg_left _ (charge_nonneg _ _)
  have he := windowTest_le_protected g h x J A K (ha A (fun _ hv => charge_support h hA hv))
  refine he.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((hr.protected _ _ _ _ _ _ A).trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => protectedHit_le g h x {i} A K) hm)) (by norm_num)

theorem hit_le_count {M : ℝ} (hm : 0 ≤ M) (hr : RecordBound g h x J I K M)
    (ha : ArmBound g h K) :
    opposite (coupling g) h x (hit g x J) ≤
      2 * M * ∑ i ∈ I, opposite (coupling g) h x (hit g x {i}) := by
  have hnorm := pairNorm_pos g h
  have hpin := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2)
    (pinProb_pos (coupling g) h x true)) (pinProb_pos (coupling g) h x false)
  apply le_of_mul_le_mul_left _ hpin
  apply le_of_mul_le_mul_left _ hnorm
  rw [mul_left_comm _ (2 * M), mul_left_comm (pairNorm g h) (2 * M),
    Finset.mul_sum _ _ (2 * pinProb _ _ _ _ * pinProb _ _ _ _),
    Finset.mul_sum _ _ (pairNorm g h)]
  simp only [hit, opposite_eq_sectorTest]
  exact sectorTest_le_count g h x J I K hm hr ha

theorem hit_le_volume {C v : ℝ} (hc : 0 ≤ C) (hv : 0 < v)
    (hr : RecordBound g h x J I K (2 * C / v)) (ha : ArmBound g h K) :
    opposite (coupling g) h x (hit g x J) ≤
      4 * C * opposite (coupling g) h x (volume g x I v) := by
  rw [opposite_volume]
  exact (hit_le_count g h x J I K (M := 2 * C / v) (by positivity) hr ha).trans_eq (by ring)

end UniqueCFT.Erasure

end
