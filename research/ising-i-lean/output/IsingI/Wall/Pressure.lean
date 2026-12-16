module

public import IsingI.Wall.Source

/-! The mixed pressure of a wall and a body source controls the length of
a run of high-response layers. The total wall strength gives a first bound
without invoking continuity of the critical plus state. -/

@[expose] public section
noncomputable section
namespace IsingI.Wall

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS

open Filter Barrier

section Finite
variable {V : Type*} [Fintype V]

/-- The supporting planes at the separate sources give a gap between the
wall-induced response and the response to the body alone. -/
theorem cross_lower (K : V → V → ℝ) (u v : V → ℝ) :
    (∑ i, v i * (mean K u i - mean K v i)) ≤ P K (u + v) - P K u - P K v := by
  have h₁ := tangent K u (u + v)
  have h₂ := tangent K v 0
  simp only [P_zero, Pi.add_apply, add_sub_cancel_left, Pi.zero_apply, zero_sub,
    neg_mul, Finset.sum_neg_distrib] at h₁ h₂
  simp only [mul_sub, Finset.sum_sub_distrib]
  linarith only [h₁, h₂]

/-- Uniformly in the second field, the mixed pressure costs at most the
total strength of the nonnegative first field. -/
theorem cross_upper (K : V → V → ℝ) {u : V → ℝ} (hu : 0 ≤ u) (v : V → ℝ) :
    P K (u + v) - P K u - P K v ≤ ∑ i, u i := by
  have ht := tangent K (u + v) v
  simp only [Pi.add_apply, sub_add_cancel_right, neg_mul, Finset.sum_neg_distrib] at ht
  have hs : (∑ i, u i * mean K (u + v) i) ≤ ∑ i, u i :=
    Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hu i) (mean_lt_one _ _ _).le
  linarith only [ht, hs, P_nonneg K u]

end Finite

/-- The mixed log partition function in a doubled cube. -/
def cross (N n k : ℕ) (h : ℝ) : ℝ :=
  let K := J (box (2*N))
  let u := wall (box (2*N))
  let v := body N n k h
  P K (u + v) - P K u - P K v

/-- A uniform cap for the homogeneous field of the indicated strength. -/
def FieldCap (h A : ℝ) : Prop :=
  ∀ (D : Finset Site) (x : ↥D), mean (J D) (fun _ => h) x ≤ A / 4

/-- A run of k high layers forces an extensive pressure gain at least
proportional to k times the cross-sectional area. -/
theorem eventually_cross_lower {n k : ℕ} {h A : ℝ} (hh : 0 < h) (hA : 0 < A)
    (hb : FieldCap h A) (hbad : ∀ i ∈ Finset.Ioc n (n+k), ¬AtLevel i A) :
    ∀ᶠ N : ℕ in atTop, (k : ℝ) * (h * A / 2) * (N : ℝ)^2 ≤ cross N n k h := by
  filter_upwards [eventually_slab hbad, eventually_ge_atTop (n+k)] with N hhigh hN
  let K := J (box (2*N))
  let u := wall (box (2*N))
  let v := body N n k h
  calc
    _ = (k : ℝ) * (N : ℝ)^2 * (h * A / 2) := by ring
    _ ≤ (slab N n k).card * (h * A / 2) :=
        mul_le_mul_of_nonneg_right (slab_card hN) (by positivity)
    _ = ∑ _i ∈ slab N n k, h * A / 2 := by simp
    _ ≤ ∑ i ∈ slab N n k, h * (mean K u i - mean K v i) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hm : mean K v i ≤ A / 4 := mean_body_le N n k hh.le hb i
        have hw : A ≤ mean K u i := hhigh i hi
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (by linarith only [hA, hm, hw]) hh.le
    _ = ∑ i, v i * (mean K u i - mean K v i) := by
        simp only [v, body, ite_mul, zero_mul, ← Finset.sum_filter,
          Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ ≤ _ := cross_lower K u v

/-- Cancel the cross-sectional area only after realizing every layer
simultaneously in a sufficiently large finite box. -/
theorem width_of_cross {n k : ℕ} {h A C : ℝ} (hh : 0 < h) (hA : 0 < A)
    (hb : FieldCap h A) (hbad : ∀ i ∈ Finset.Ioc n (n+k), ¬AtLevel i A)
    (hu : ∀ᶠ N : ℕ in atTop, cross N n k h ≤ C * (N : ℝ)^2) :
    (k : ℝ) * (h * A / 2) ≤ C := by
  obtain ⟨N, hlo, hhi, hN⟩ :=
    ((eventually_cross_lower hh hA hb hbad).and (hu.and (eventually_gt_atTop 0))).exists
  exact (mul_le_mul_iff_left₀ (show 0 < (N : ℝ)^2 by positivity)).mp (hlo.trans hhi)

/-- A crude bound that is available at every level, including the first
one, where no separator estimate has been established yet. -/
theorem crude_width {n k : ℕ} {h A : ℝ} (hh : 0 < h) (hA : 0 < A)
    (hb : FieldCap h A) (hbad : ∀ i ∈ Finset.Ioc n (n+k), ¬AtLevel i A) :
    (k : ℝ) * (h * A / 2) ≤ 25 * criticalBeta := by
  refine width_of_cross hh hA hb hbad ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact (cross_upper _ (wall_nonneg _) _).trans (wall_dose hN)

/-- A positive homogeneous cap already implies the existence of a good
depth. This argument needs neither a periodic limit nor an a priori
limit for the plus-boundary magnetization. -/
theorem exists_level {h A : ℝ} (hh : 0 < h) (hA : 0 < A) (hb : FieldCap h A) :
    ∃ n : ℕ, 0 < n ∧ AtLevel n A := by
  by_contra! hnone
  obtain ⟨k, hk⟩ := exists_nat_gt (25 * criticalBeta / (h * A / 2))
  apply ((div_lt_iff₀ (show 0 < _ by positivity)).mp hk).not_ge
  exact crude_width (n := 0) hh hA hb fun i hi => hnone i (Finset.mem_Ioc.mp hi).1

end IsingI.Wall
end
