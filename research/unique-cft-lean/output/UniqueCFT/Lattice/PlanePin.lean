module

public import UniqueCFT.Lattice.PlaneBox
public import UniqueCFT.Entropy.StatePattern
public import Mathlib.Probability.ConditionalProbability

/-!
# Conditioning a free box on a plane pattern

Every compatible plane pattern has strictly positive weight. The
conditional three-block table is the original Boltzmann sum with the
four patterns prescribed, divided by the single pin partition function.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy MeasureTheory QFTModel.Ising3D
open scoped Classical

variable {n : ℕ} {k s U V M : Finset PlaneSite}

/-- Boltzmann sum of a plane event, using all three-dimensional spins. -/
def planeBoxEventWeight (n : ℕ) (E : Set (PlaneSite → Bool)) : ℝ :=
  ∑ σ : BoxConfig n, if planeBoxRead σ ∈ E then weight criticalBeta .free σ else 0

theorem planeBoxLaw_eventWeight (n : ℕ) {E : Set (PlaneSite → Bool)} (hE : MeasurableSet E) :
    (planeBoxLaw n).toMeasure.real E = planeBoxEventWeight n E / freeBoxPartition n := by
  rw [planeBoxLaw_apply n hE]
  simp only [boxExpectation, Set.indicator_apply, Pi.one_apply, ite_mul, one_mul, zero_mul,
    planeBoxEventWeight, freeBoxPartition]

/-- Extend a pattern by a deterministic spin at all unobserved sites. -/
theorem exists_boxConfig_pattern (hs : s ⊆ planeBox n) (x : Pattern s) :
    ∃ σ : BoxConfig n, planeBoxRead σ ∈ cylinder x := by
  let ω : PlaneSite → Bool := fun i => if hi : i ∈ s then x ⟨i, hi⟩ else false
  let σ : BoxConfig n := fun i => ω ![i.val 1, i.val 2]
  refine ⟨σ, ?_⟩
  change readPattern s (planeBoxRead σ) = x
  funext i
  have he : ![(planeEmbed i.val) 1, (planeEmbed i.val) 2] = i.val := by
    funext j
    fin_cases j <;> rfl
  rw [readPattern, planeBoxRead_of_mem σ (hs i.prop)]
  change ω ![(planeEmbed i.val) 1, (planeEmbed i.val) 2] = x i
  rw [he]
  exact dite_eq_left i.prop

theorem planeBoxEventWeight_pos (hs : s ⊆ planeBox n) (x : Pattern s) :
    0 < planeBoxEventWeight n (cylinder x) := by
  obtain ⟨σ, hσ⟩ := exists_boxConfig_pattern hs x
  unfold planeBoxEventWeight
  exact Finset.sum_pos' (fun τ _ => ite_nonneg (freeBoxWeight_pos τ).le le_rfl)
    ⟨σ, Finset.mem_univ _, by rw [ite_eq_left hσ]; exact freeBoxWeight_pos σ⟩

theorem planeBoxLaw_cylinder_pos (hs : s ⊆ planeBox n) (x : Pattern s) :
    0 < (planeBoxLaw n).toMeasure.real (cylinder x) := by
  rw [planeBoxLaw_eventWeight n (measurableSet_cylinder x)]
  exact div_pos (planeBoxEventWeight_pos hs x) (freeBoxPartition_pos n)

variable (hk : k ⊆ planeBox n) (p : Pattern k)

/-- The normalization after fixing the specified spin pattern. -/
def planePinnedPartition (_hk : k ⊆ planeBox n) (p : Pattern k) : ℝ :=
  planeBoxEventWeight n (cylinder p)

theorem planePinnedPartition_pos : 0 < planePinnedPartition hk p :=
  planeBoxEventWeight_pos hk p

/-- Probability of the whole plane given the prescribed pattern. -/
def planePinnedLaw (hk : k ⊆ planeBox n) (p : Pattern k) :
    ProbabilityMeasure (PlaneSite → Bool) :=
  ⟨ProbabilityTheory.cond (planeBoxLaw n).toMeasure (cylinder p),
    ProbabilityTheory.cond_isProbabilityMeasure (by
      intro h
      have hp := planeBoxLaw_cylinder_pos hk p
      rw [measureReal_def, h, ENNReal.toReal_zero] at hp
      exact lt_irrefl _ hp)⟩

theorem planePinnedLaw_apply {E : Set (PlaneSite → Bool)} (hE : MeasurableSet E) :
    (planePinnedLaw hk p).toMeasure.real E =
      planeBoxEventWeight n (cylinder p ∩ E) / planePinnedPartition hk p := by
  have he : (planePinnedLaw hk p).toMeasure.real E =
      (planeBoxLaw n).toMeasure.real (cylinder p ∩ E) /
        (planeBoxLaw n).toMeasure.real (cylinder p) := by
    rw [planePinnedLaw, ProbabilityMeasure.coe_mk, measureReal_def,
      ProbabilityTheory.cond_apply (measurableSet_cylinder p), ENNReal.toReal_mul,
      ENNReal.toReal_inv, div_eq_inv_mul, measureReal_def, measureReal_def]
  rw [he, planeBoxLaw_eventWeight n ((measurableSet_cylinder p).inter hE),
    planeBoxLaw_eventWeight n (measurableSet_cylinder p), planePinnedPartition,
    div_div_div_cancel_right₀ (freeBoxPartition_pos n).ne']

/-- Unnormalized weight of a second pattern in the pinned box. -/
def planePinnedWeight (_hk : k ⊆ planeBox n) (p : Pattern k) (_hs : s ⊆ planeBox n)
    (x : Pattern s) : ℝ := planeBoxEventWeight n (cylinder p ∩ cylinder x)

theorem planePinnedWeight_pos (hs : s ⊆ planeBox n) (hd : Disjoint k s) (x : Pattern s) :
    0 < planePinnedWeight hk p hs x := by
  rw [planePinnedWeight, ← cylinder_split_symm hd rfl]
  exact planeBoxEventWeight_pos (Finset.union_subset hk hs) _

/-- Probability of three plane records under the conditional law. -/
def planePinnedTable (hk : k ⊆ planeBox n) (p : Pattern k)
    (u : Pattern U) (v : Pattern V) (m : Pattern M) : ℝ :=
  planeBoxEventWeight n (cylinder p ∩ ((cylinder u ∩ cylinder v) ∩ cylinder m)) /
    planePinnedPartition hk p

theorem planePinnedTable_eq (u : Pattern U) (v : Pattern V) (m : Pattern M) :
    planePinnedTable hk p u v m = (planePinnedLaw hk p).toMeasure.real
      ((cylinder u ∩ cylinder v) ∩ cylinder m) :=
  (planePinnedLaw_apply hk p (((measurableSet_cylinder u).inter
    (measurableSet_cylinder v)).inter (measurableSet_cylinder m))).symm

theorem planePinnedTable_pos (hu : U ⊆ planeBox n) (hv : V ⊆ planeBox n)
    (hm : M ⊆ planeBox n) (hku : Disjoint k U) (hkv : Disjoint k V) (hkm : Disjoint k M)
    (huv : Disjoint U V) (hum : Disjoint U M) (hvm : Disjoint V M)
    (u : Pattern U) (v : Pattern V) (m : Pattern M) :
    0 < planePinnedTable hk p u v m := by
  have hd : Disjoint k (U ∪ V ∪ M) := by
    simp only [Finset.disjoint_union_right]
    exact ⟨⟨hku, hkv⟩, hkm⟩
  rw [planePinnedTable, ← cylinder_splitThree_symm huv hum hvm rfl]
  exact div_pos (planePinnedWeight_pos hk p (Finset.union_subset
    (Finset.union_subset hu hv) hm) hd _) (planePinnedPartition_pos hk p)

theorem sum_planePinnedTable (U V M : Finset PlaneSite) :
    ∑ m : Pattern M, ∑ u : Pattern U, ∑ v : Pattern V, planePinnedTable hk p u v m = 1 := by
  simp_rw [planePinnedTable_eq]
  exact sum_three_cylinder (planePinnedLaw hk p) U V M

end UniqueCFT
end
