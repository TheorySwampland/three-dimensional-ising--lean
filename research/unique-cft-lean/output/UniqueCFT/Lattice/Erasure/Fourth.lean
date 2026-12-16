module

public import UniqueCFT.Lattice.Erasure.Covariance

/-!
# Fourth moment of the terminal cluster

First condition on the uncolored bonds, then compare the count to the
signed block sum. The comparison is in the ensemble with the terminal
colors fixed in opposite directions, even in an arbitrary common field.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Erasure

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open RandomCurrent Graph
open UniqueCFT.Mixing UniqueCFT.Mirror UniqueCFT.Observation
open IsingI.Harnack (coupling)

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

private theorem average_fourth (w f : (V → Bool) → ℝ) (hw : ∀ σ, 0 ≤ w σ)
    (a : ℝ) :
    4 * a ^ 3 * spinAvg (fun σ => w σ * f σ) ≤
      spinAvg (fun σ => w σ * f σ ^ 4) + 3 * a ^ 4 * spinAvg w := by
  rw [← spinAvg_mul_left, ← spinAvg_mul_left]
  simp only [spinAvg, ← add_div, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ => ?_) (by positivity)
  rw [mul_left_comm, mul_comm (3 * a ^ 4), ← mul_add]
  exact mul_le_mul_of_nonneg_left (fourth_tangent _ _) (hw σ)

variable (g : Graph V E)

/-- The signed block observable in a specified sector. -/
def sectorBlock (D I : Finset V) (σ : V → Bool) : ℝ :=
  ∑ i ∈ I, onSector D i σ

private theorem count_color {D : Finset V} {x : V} (hx : x ∈ D) (I : Finset V)
    {B : Finset E} (hb : B ⊆ g.edges D) :
    fkBond g D B * spinAvg (fun σ => (if fkAligned g B σ then 1 else 0) *
      (DSS.sgn (σ x) * sectorBlock D I σ)) = fkMass g D B * count g x I B := by
  simp only [sectorBlock, count, Finset.mul_sum, spinAvg, ite_mul, one_mul, zero_mul]
  simp only [← mul_div_assoc, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa only [spinAvg, ← mul_div_assoc, Finset.mul_sum,
    Finset.sum_div] using color_pair_sector g hx i hb

private theorem count_color_fourth {D : Finset V} {x : V} (hx : x ∈ D) (I : Finset V)
    {B : Finset E} (hb : B ⊆ g.edges D) :
    fkMass g D B * count g x I B ^ 4 ≤
      fkBond g D B * spinAvg (fun σ => if fkAligned g B σ then sectorBlock D I σ ^ 4 else 0) := by
  let w (σ : V → Bool) : ℝ := if fkAligned g B σ then 1 else 0
  let f (σ : V → Bool) := DSS.sgn (σ x) * sectorBlock D I σ
  have hw (σ : V → Bool) : 0 ≤ w σ := by unfold w; split <;> norm_num
  have hf (σ : V → Bool) :
      w σ * f σ ^ 4 = if fkAligned g B σ then sectorBlock D I σ ^ 4 else 0 := by
    have hs : DSS.sgn (σ x) ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq (DSS.sgn _), DSS.sgn_sq, one_pow]
    simp only [w, f, mul_pow, hs, one_mul, ite_mul, zero_mul]
  have he : fkBond g D B * spinAvg (fun σ => w σ * f σ) =
      fkMass g D B * count g x I B := count_color g hx I hb
  have hm : fkBond g D B * spinAvg w = fkMass g D B := rfl
  have h := mul_le_mul_of_nonneg_left (average_fourth w f hw (count g x I B))
    (fkBond_nonneg g D B)
  simp only [hf] at h
  rw [mul_left_comm, he, mul_add, mul_left_comm (fkBond g D B) (3 * _), hm] at h
  linarith only [h]

theorem count_fourth {D : Finset V} {x : V} (hx : x ∈ D) (I : Finset V) :
    (∑ B ∈ (g.edges D).powerset, fkMass g D B * count g x I B ^ 4) ≤
      spinAvg (fun σ => Mirror.weight g D σ * sectorBlock D I σ ^ 4) := by
  rw [weight_eq, fkExpansion]
  exact Finset.sum_le_sum fun _ hb => count_color_fourth g hx I (Finset.mem_powerset.mp hb)

variable (h : V → ℝ) (x : V) (I : Finset V)

private theorem sector_fourth :
    sectorTest g h x (fun B => count g x I B ^ 4) ≤
      pairNorm g h * independent (coupling g) h (fun σ τ =>
        if σ x ≠ τ x then (∑ i ∈ I, delta i σ τ)^4 else 0) := by
  rw [common_field_expansion, sectorTest]
  refine Finset.sum_le_sum fun S _ => ?_
  simp only [ne_eq, merge_agree, delta_merge_eq]
  by_cases hx : x ∈ S
  · simp [hx, spinAvg]
  · simp only [hx, not_false_eq_true, ↓reduceIte, spinAvg_mul_left]
    rw [spinAvg_mul_right]
    exact mul_le_mul_of_nonneg_left
      (count_fourth (doubled g) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩) I)
      (fieldZ_pos g h S).le

theorem opposite_count_fourth :
    opposite (coupling g) h x (clusterTest g (fun B => count g x I B ^ 4)) ≤
      opposite (coupling g) h x (fun σ τ => (∑ i ∈ I, delta i σ τ) ^ 4) := by
  have hs (σ τ : V → Bool) : (∑ i ∈ I, delta i σ τ)^4 = (∑ i ∈ I, delta i τ σ)^4 := by
    have he (i : V) : delta i τ σ = -delta i σ τ := by simp [delta, ← neg_div, neg_sub]
    simp only [he, Finset.sum_neg_distrib, Even.neg_pow (by decide : Even 4)]
  have hu := sector_fourth g h x I
  rw [← opposite_eq_sectorTest, independent_dissent _ _ _ _ hs] at hu
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_left hu (pairNorm_pos g h))
    (mul_pos (mul_pos (by norm_num) (pinProb_pos _ _ _ _)) (pinProb_pos _ _ _ _))

/-- The fourth moment of the conditional cluster volume is bounded by
the fourth moment of the signed spin difference in the same receiver set. -/
theorem volume_fourth (v : ℝ) :
    opposite (coupling g) h x (fun σ τ => volume g x I v σ τ ^ 4) ≤
      opposite (coupling g) h x (fun σ τ => (∑ i ∈ I, delta i σ τ) ^ 4) / v ^ 4 := by
  refine le_trans ?_ (div_le_div_of_nonneg_right (opposite_count_fourth g h x I) (by positivity))
  simp only [opposite, Mixture.pairMean, Finset.sum_div, volume, div_pow, ← mul_div_assoc]
  refine Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun τ _ =>
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (pinnedLaw_nonneg _ _ _ _ _) (pinnedLaw_nonneg _ _ _ _ _))) (by positivity)
  exact bondTest_fourth _ _ _ _

end UniqueCFT.Erasure

end
