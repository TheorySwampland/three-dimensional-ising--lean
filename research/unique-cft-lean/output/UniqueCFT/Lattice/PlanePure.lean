module

public import UniqueCFT.Entropy.StatePure
public import UniqueCFT.Lattice.PlaneMixing
import Mathlib.Tactic.Linarith

/-!
# Purity of the critical Ising square-root plane state

Distant joint laws in the critical plane inherit a uniform odds bound from
the free cubic boxes. The resulting relative mixing estimates imply purity
of the infinite compatible family on the complex local spin algebras.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Mixing Filter MeasureTheory QFTModel.Ising3D

theorem Entropy.jointWeight_le_of_crossRatio {ι : Type*} [DecidableEq ι]
    {μ : ProbabilityMeasure (ι → Bool)} {s t : Finset ι} {D : ℝ}
    (h : CrossRatioBound (fun (x : Pattern s) (z : Pattern t) => jointWeight μ x z) D)
    (x : Pattern s) (z : Pattern t) :
    jointWeight μ x z ≤ D * weight μ x * weight μ z := by
  have hs := Finset.sum_le_sum (s := Finset.univ) fun y _ =>
    Finset.sum_le_sum (s := Finset.univ) fun w _ => h x y z w
  simp only [← Finset.mul_sum, ← Finset.sum_mul, sum_jointWeight, sum_jointWeight_left,
    sum_weight, mul_one] at hs
  simpa only [mul_assoc] using hs

/-- A fixed interior can be separated from arbitrarily many exterior
spins with an odds cost as close to one as desired. -/
theorem planeLaw_farOdds (ν : CriticalState) (s : Finset PlaneSite) {D : ℝ} (hD : 1 < D) :
    ∃ u : Finset PlaneSite, s ⊆ u ∧ ∀ t, Disjoint t u →
      CrossRatioBound (fun (x : Pattern s) (z : Pattern t) => jointWeight (planeLaw ν) x z) D := by
  obtain ⟨b, C, _, _, hc⟩ := exists_exterior_crossRatio ν
  obtain ⟨a, _, hcost⟩ := exists_density_cost_le_half ν (C / (D - 1))
  obtain ⟨r, hr, hs⟩ := ((eventually_gt_atTop 0).and
    (tendsto_planeBox.eventually (eventually_ge_atTop s))).exists
  let R := max a b * r
  have haR : a * r ≤ R := Nat.mul_le_mul_right r (le_max_left _ _)
  have hbR : b * r ≤ R := Nat.mul_le_mul_right r (le_max_right _ _)
  have hR := hcost r R hr haR
  rw [div_mul_eq_mul_div, div_le_iff₀ (sub_pos.mpr hD)] at hR
  refine ⟨s ∪ planeBox R, Finset.subset_union_left, fun t ht => ?_⟩
  have hd : Disjoint s t := (ht.mono_right Finset.subset_union_left).symm
  apply CrossRatioBound.of_tendsto (P := fun n x z => jointWeight (planeBoxLaw n) x z)
    (l := atTop) (fun x z => (planeBoxLaw_converges ν).inter_cylinder hd x z)
  filter_upwards [tendsto_planeBox.eventually (eventually_ge_atTop s),
    tendsto_planeBox.eventually (eventually_ge_atTop t)] with n hsn htn
  have hv := planeBoxLaw_crossRatio hc hr hbR hsn htn (Finset.empty_subset _)
    hs (ht.mono_right Finset.subset_union_right) (fun _ => false)
  have hv' := hv.mono (D := D) (fun _ _ => measureReal_nonneg) (by linarith only [hR, hD])
  intro x y z w
  simpa only [pinnedTable, Entropy.cylinder_empty, Set.inter_univ, jointWeight] using hv' x y z w

theorem planeLaw_farMixing (ν : CriticalState) : FarMixing (planeLaw ν) := by
  intro s D hD
  obtain ⟨u, hs, hu⟩ := planeLaw_farOdds ν s hD
  exact ⟨u, hs, fun t ht => jointWeight_le_of_crossRatio (hu t ht)⟩

/-- Every compatible positive splitting of the critical Ising square-root
plane density family is scalar, including complex splittings. -/
theorem planePure (ν : CriticalState) : PureState (planeLaw ν) :=
  (planeLaw_farMixing ν).pureState

end UniqueCFT
end
