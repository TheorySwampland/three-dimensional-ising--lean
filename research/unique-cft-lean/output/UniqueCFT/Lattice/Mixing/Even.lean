module

public import UniqueCFT.Lattice.Mixing.Crossing
public import UniqueCFT.Lattice.Mixing.Difference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The even-channel gain in an arbitrary finite graph

The two independent spin systems use complementary vertex sets. Their
crossing probabilities have opposite monotonicity, so a double crossing
costs at most the square of a single crossing probability.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open RandomCurrent RandomCurrent.Graph
open UniqueCFT.Mirror

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E) (D U W : Finset V)

lemma replica_mass_eq :
    (∑ S ∈ D.powerset, (doubled g).Z S 0 * (doubled g).Z (D \ S) 0) =
      2 ^ D.card * (g.Z D 0) ^ 2 := by
  have h := replica_expansion_of_local_right g D (fun _ _ => 1) (fun _ _ _ _ => rfl)
  simpa only [mul_one, spinAvg_mul_left, spinAvg_mul_right, spinAvg_weight, partition, sq] using h

lemma replicaCross_nonneg : 0 ≤ replicaCross g D U W := by
  rw [replicaCross_eq]
  exact div_nonneg (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (sectorWeight_pos _ _ _ _ _ _).le (fkConnection_nonneg _ _ _ _))
    (Finset.sum_nonneg fun _ _ => (sectorWeight_pos _ _ _ _ _ _).le)

private lemma two_crossings {M A B Q p : ℝ} (hm : 0 < M) (h : M * Q ≤ B * A)
    (ha : p = A / M) (hb : p = B / M) :
    Q ≤ M * p ^ 2 := by
  rw [eq_div_iff hm.ne'] at ha hb
  rw [← ha, ← hb] at h
  apply (mul_le_mul_iff_right₀ hm).mp
  exact h.trans_eq (by ring)

lemma replica_double_crossing :
    (∑ S ∈ D.powerset, (doubled g).Z S 0 * (doubled g).Z (D \ S) 0 *
      (fkConnection (doubled g) S U W * fkConnection (doubled g) (D \ S) U W)) ≤
      (∑ S ∈ D.powerset, (doubled g).Z S 0 * (doubled g).Z (D \ S) 0) *
        (replicaCross g D U W) ^ 2 := by
  let k := doubled g
  have h := sector_negative k k D ∅ ∅ (fun S => fkConnection k S U W)
    (fun S => fkConnection k (D \ S) U W) (fun _ => fkConnection_nonneg _ _ _ _)
    (fun _ => fkConnection_nonneg _ _ _ _) (fun _ _ hST => fkConnection_mono _ hST _ _)
    (fun _ _ hST => fkConnection_mono _ (Finset.sdiff_subset_sdiff (le_refl _) hST) _ _)
  simp only [sectorWeight, Finset.union_empty] at h
  refine two_crossings (replica_normalizer_pos k D) h ?_ ?_
  · simpa only [sectorWeight, Finset.union_empty] using replicaCross_eq g D U W
  · simp only [replicaCross, conv, crossingMass, partition, k, mul_assoc]

variable {U W} {F H : (V → Bool) → ℝ}

/-- Bounded spin-even tests gain two powers of the replica crossing probability.
Only the first observable needs to be even. -/
theorem covariance_even_replica (hu : U ⊆ D)
    (hf : ∀ σ, |F σ| ≤ 1) (hh : ∀ σ, |H σ| ≤ 1)
    (lf : SpinLocal U F) (lh : SpinLocal W H) (he : ∀ σ, F (fun v => !σ v) = F σ) :
    |DSS.average (Wiring.couplingOn g D) 0 (fun σ => F σ * H σ) -
      DSS.average (Wiring.couplingOn g D) 0 F * DSS.average (Wiring.couplingOn g D) 0 H| ≤
      2 * (replicaCross g D U W) ^ 2 := by
  let K := fun σ τ => differenceTest F σ τ * H σ
  have hK (σ τ τ' : V → Bool) (ht : ∀ v ∈ D, τ v = τ' v) : K σ τ = K σ τ' := by
    unfold K differenceTest
    rw [lf.mono hu τ τ' ht]
  have hbound : |2 ^ D.card * twoMoment g D K| ≤
      (2 ^ D.card * (g.Z D 0) ^ 2) * (replicaCross g D U W) ^ 2 := by
    rw [twoMoment, ← replica_expansion_of_local_right g D K hK, ← replica_mass_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (replica_double_crossing g D U W))
    exact Finset.sum_le_sum fun S _ => sector_difference_bound g D S hf hh lf lh he
  have hp : 0 < (2 : ℝ) ^ D.card * (g.Z D 0) ^ 2 :=
    mul_pos (by positivity) (sq_pos_of_pos (g.Z_pos D))
  unfold K at hbound
  rw [twoMoment_difference, ← mul_assoc, abs_mul, abs_of_pos hp,
    mul_le_mul_iff_right₀ hp, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm _ (2 : ℝ)] at hbound
  exact hbound

lemma replicaCross_le_twice (hs : U ∪ W ⊆ D) :
    replicaCross g D U W ≤ 2 * Wiring.wiredCorrelation (Wiring.couplingOn g D) U W := by
  have hn := Wiring.wiredCorrelation_nonneg (Wiring.couplingOn_nonneg g D) U W
  by_cases hu : U.Nonempty ∧ W.Nonempty
  · exact (replicaCross_le_correlation g D hu.1 hu.2 hs).trans
      (div_le_self (by positivity) (le_add_of_nonneg_right (sq_nonneg _)))
  · have hz (S : Finset V) : fkConnection (doubled g) S U W = 0 := by
      have hnone (B : Finset E) : ¬fkConnects (doubled g) U W B := by
        rintro ⟨x, hx, y, hy, _⟩
        exact hu ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
      simp [fkConnection, hnone]
    rw [replicaCross_eq]
    simp only [hz, mul_zero, Finset.sum_const_zero, zero_div]
    exact mul_nonneg (by norm_num) hn

/-- In the original finite graph the squared strong-field wiring correlation
controls all bounded even covariances, including empty observed blocks. -/
theorem covariance_even_wired (hs : U ∪ W ⊆ D)
    (hf : ∀ σ, |F σ| ≤ 1) (hh : ∀ σ, |H σ| ≤ 1)
    (lf : SpinLocal U F) (lh : SpinLocal W H) (he : ∀ σ, F (fun v => !σ v) = F σ) :
    |DSS.average (Wiring.couplingOn g D) 0 (fun σ => F σ * H σ) -
      DSS.average (Wiring.couplingOn g D) 0 F * DSS.average (Wiring.couplingOn g D) 0 H| ≤
      8 * (Wiring.wiredCorrelation (Wiring.couplingOn g D) U W) ^ 2 := by
  refine (covariance_even_replica g D (Finset.Subset.trans Finset.subset_union_left hs)
    hf hh lf lh he).trans ?_
  have hd := pow_le_pow_left₀ (replicaCross_nonneg g D U W) (replicaCross_le_twice g D hs) 2
  linarith only [hd]

end UniqueCFT.Mixing

end
