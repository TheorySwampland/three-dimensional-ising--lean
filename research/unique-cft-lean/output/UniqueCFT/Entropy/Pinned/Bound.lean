module

public import UniqueCFT.Entropy.Pinned.Profile
public import UniqueCFT.Entropy.Partition.Square

/-! Uniform bounds after arbitrary prior spin measurements.

The branch estimates are taken only on positive-probability outcomes.
Averaging over the complete record costs no factor depending on the
number of possible patterns. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pinned

open Matrix
open MeasureTheory Mutual
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [DecidableEq ι] (ν : ProbabilityMeasure (ι → Bool))
  {U Z A B : Finset ι} {C L δ d₀ : ℝ}

theorem info_le_of_branches (ha : A ⊆ U \ Z) (hb : B ⊆ U \ Z)
    (h : ∀ p : Pattern Z, 0 < weight ν p →
      cmi (finiteEntropy (PinnedLaw ν p) (U \ Z)) A ∅ B ≤ L) :
    Partition.info (profile ν U) Z A B ≤ L := by
  rw [info_eq_average ν ha hb]
  calc
    _ ≤ ∑ p : Pattern Z, weight ν p * L := by
      refine Finset.sum_le_sum fun p _ => ?_
      rcases (weight_nonneg ν p).eq_or_lt with hp | hp
      · rw [← hp, zero_mul, zero_mul]
      exact mul_le_mul_of_nonneg_left (h p hp) hp.le
    _ = L := by rw [← Finset.sum_mul, sum_weight, one_mul]

theorem info_le_log (ha : A ⊆ U \ Z) (hb : B ⊆ U \ Z) (hd : Disjoint A B)
    (h : ∀ p : Pattern Z, 0 < weight ν p →
      ProductBound (finiteJoint (PinnedLaw ν p) (U \ Z) hd) C) :
    Partition.info (profile ν U) Z A B ≤ Real.log C :=
  info_le_of_branches ν ha hb fun p hp =>
    cmi_finiteEntropy_le_log _ _ hd (Finset.union_subset ha hb) (h p hp)

theorem info_le_of_close (ha : A ⊆ U \ Z) (hb : B ⊆ U \ Z) (hd : Disjoint A B)
    (h : ∀ p : Pattern Z, 0 < weight ν p →
      ProductBound (finiteJoint (PinnedLaw ν p) (U \ Z) hd) C) (hδ : 0 ≤ δ)
    (hclose : ∀ p : Pattern Z, 0 < weight ν p →
      let M := finiteJoint (PinnedLaw ν p) (U \ Z) hd
      ∀ X, |((M - product M) * X).trace| ≤ δ * ‖X‖) :
    Partition.info (profile ν U) Z A B ≤
      (5 + 2 * Real.sqrt C + C / 4) * δ ^ (1 / 4 : ℝ) := by
  refine info_le_of_branches ν ha hb fun p hp => ?_
  rw [cmi_finiteEntropy_eq_info _ _ hd (Finset.union_subset ha hb)]
  exact (h p hp).info_le_quarter (finiteJoint_posSemidef _ _ hd)
    (trace_finiteJoint _ _ hd) hδ (hclose p hp)

/-- A uniform square estimate in any fixed observation frame. -/
theorem squareBound_of_product {pos : ι → ℂ}
    (h : ∀ {Z P Q : Finset ι}, Z ⊆ U → P ⊆ U \ Z → Q ⊆ U \ Z → ∀ hd : Disjoint P Q,
      ∀ x y l d : ℝ, 0 < l → 0 < d → d₀ ≤ d →
        (∀ i ∈ P, Partition.InSquare x y l (pos i)) →
        (∀ i ∈ Q, Partition.Away x y l d (pos i)) →
        ∀ p : Pattern Z, 0 < weight ν p →
          ProductBound (finiteJoint (PinnedLaw ν p) (U \ Z) hd)
            (Real.exp (C * (1 + l / d)))) :
    Partition.SquareBound U (profile ν U) pos C d₀ := by
  intro Z P Q hz hp hq hd x y l d hl hd' hd₀ hP hQ
  have hh := info_le_log ν hp hq hd (h hz hp hq hd x y l d hl hd' hd₀ hP hQ)
  rwa [Real.log_exp] at hh

end UniqueCFT.Entropy.Pinned
end
