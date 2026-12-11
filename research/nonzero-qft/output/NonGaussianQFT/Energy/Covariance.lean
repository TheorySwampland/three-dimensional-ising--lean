module

public import NonGaussianQFT.Energy.Basic
import NonzeroQFT.SelectionGibbs
import NonzeroQFT.SelectionMoment

/-! Positivity and lattice symmetries of the covariance and its variational
inverse. The symmetries act on both the test and source in the supremum, so
these identities require no energy estimate. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice

open MeasureTheory

theorem support_shift (z : Site) (u : Profile) :
    (shift z u).support = u.support.map (Equiv.addRight z).toEmbedding := rfl

theorem support_mirror (i : Fin 3) (u : Profile) :
    (mirror i u).support = u.support.map (reflectSite i).toEmbedding := rfl

@[simp] theorem shift_zero (u : Profile) : shift 0 u = u := by
  ext x
  simp

theorem shift_add (z w : Site) (u : Profile) : shift (z + w) u = shift z (shift w u) := by
  ext x
  simp only [shift_apply, sub_add_eq_sub_sub]

theorem shift_comm (z w : Site) (u : Profile) : shift z (shift w u) = shift w (shift z u) := by
  rw [← shift_add, ← shift_add, add_comm]

@[simp] theorem reflectSite_invol (i : Fin 3) (x : Site) : reflectSite i (reflectSite i x) = x :=
  (reflectSite i).symm_apply_apply x

theorem reflectSite_sub (i : Fin 3) (x y : Site) :
    reflectSite i (x - y) = reflectSite i x - reflectSite i y := by
  ext j
  by_cases hj : j = i
  · subst j
    simp [reflectSite_apply]
    abel
  · simp [reflectSite_apply, hj]

@[simp] theorem mirror_mirror (i : Fin 3) (u : Profile) : mirror i (mirror i u) = u := by
  ext x
  simp

theorem mirror_shift (i : Fin 3) (z : Site) (u : Profile) :
    mirror i (shift z u) = shift (reflectSite i z) (mirror i u) := by
  ext x
  simp [reflectSite_sub]

theorem dot_symm (u v : Profile) : dot u v = dot v u := by
  rw [dot_eq, dot_eq]
  calc
    _ = ∑ x ∈ u.support ∪ v.support, u x * v x :=
      Finset.sum_subset Finset.subset_union_left fun x _ hx => by
        rw [Finsupp.notMem_support_iff.mp hx, zero_mul]
    _ = ∑ x ∈ u.support ∪ v.support, v x * u x :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = _ := (Finset.sum_subset Finset.subset_union_right fun x _ hx => by
      rw [Finsupp.notMem_support_iff.mp hx, zero_mul]).symm

theorem dot_nonneg (u : Profile) : 0 ≤ dot u u := by
  rw [dot_eq]
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem dot_shift (z : Site) (u v : Profile) : dot (shift z u) (shift z v) = dot u v := by
  simp only [dot_eq, support_shift, Finset.sum_map, Equiv.toEmbedding_apply,
    Equiv.coe_addRight, shift_apply, add_sub_cancel_right]

theorem dot_mirror (i : Fin 3) (u v : Profile) : dot (mirror i u) (mirror i v) = dot u v := by
  simp only [dot_eq, support_mirror, Finset.sum_map, Equiv.toEmbedding_apply,
    mirror_apply, reflectSite_invol]

/-- The covariance form is the expectation of the product of the weighted spins. -/
theorem cov_eq_integral (ν : CriticalState) (u v : Profile) :
    cov ν u v = ∫ σ, (∑ x ∈ u.support, u x * spinValue σ x) *
      (∑ y ∈ v.support, v y * spinValue σ y) ∂ν.val.toMeasure := by
  rw [cov_eq]
  simpa only [add_zero] using
    (integral_finset_spin_mul ν.val u.support v.support u v 0 0 _ ν.correlate).symm

theorem cov_symm (ν : CriticalState) (u v : Profile) : cov ν u v = cov ν v u := by
  rw [cov_eq_integral, cov_eq_integral]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)

theorem cov_nonneg (ν : CriticalState) (u : Profile) : 0 ≤ cov ν u u := by
  rw [cov_eq_integral]
  exact integral_nonneg fun _ => mul_self_nonneg _

theorem cov_shift (ν : CriticalState) (z : Site) (u v : Profile) :
    cov ν (shift z u) (shift z v) = cov ν u v := by
  simp only [cov_eq, support_shift, Finset.sum_map, Equiv.toEmbedding_apply,
    Equiv.coe_addRight, shift_apply, add_sub_cancel_right, add_sub_add_right_eq_sub]

theorem cov_mirror (ν : CriticalState) (i : Fin 3) (u v : Profile) :
    cov ν (mirror i u) (mirror i v) = cov ν u v := by
  have h (x : Site) : spinCorrelation ν (reflectSite i x) = spinCorrelation ν x :=
    ν.spinCorrelation_reflect x i
  simp only [cov_eq, support_mirror, Finset.sum_map, Equiv.toEmbedding_apply,
    mirror_apply, reflectSite_invol, ← reflectSite_sub, h]

theorem gradientSq_nonneg (v : Profile) : 0 ≤ gradientSq v :=
  Finset.sum_nonneg fun _ _ => dot_nonneg _

theorem cost_nonneg (r : ℕ) (v : Profile) : 0 ≤ cost r v :=
  add_nonneg (dot_nonneg _) (mul_nonneg (sq_nonneg _) (gradientSq_nonneg _))

theorem gradientSq_shift (z : Site) (v : Profile) : gradientSq (shift z v) = gradientSq v := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [shift_comm _ z, ← map_sub, dot_shift]

theorem cost_shift (r : ℕ) (z : Site) (v : Profile) : cost r (shift z v) = cost r v := by
  rw [cost, cost, dot_shift, gradientSq_shift]

theorem energy_shift (ν : CriticalState) (z : Site) (u : Profile) :
    energy ν (shift z u) = energy ν u := by
  unfold energy
  rw [← (shift z).surjective.iSup_comp (fun v => 2 * dot v (shift z u) - cov ν v v)]
  simp only [dot_shift, cov_shift]

theorem energy_mirror (ν : CriticalState) (i : Fin 3) (u : Profile) :
    energy ν (mirror i u) = energy ν u := by
  unfold energy
  rw [← (mirror i).surjective.iSup_comp (fun v => 2 * dot v (mirror i u) - cov ν v v)]
  simp only [dot_mirror, cov_mirror]

theorem cross_shift (ν : CriticalState) (z : Site) (u v : Profile) :
    cross ν (shift z u) (shift z v) = cross ν u v := by
  rw [cross, ← map_add, ← map_sub, energy_shift, energy_shift, cross]

theorem cross_mirror (ν : CriticalState) (i : Fin 3) (u v : Profile) :
    cross ν (mirror i u) (mirror i v) = cross ν u v := by
  rw [cross, ← map_add, ← map_sub, energy_mirror, energy_mirror, cross]

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice
end
