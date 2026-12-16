module

public import UniqueCFT.Lattice.Report.Law
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Stability of the normalized finite-table cosine. The table size
is fixed before taking a long orbit segment, so the constant may
depend on every table weight, but not on the two laws being tested. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Law

variable {A : Type*} [Fintype A]

theorem mean_distance (p q : Law A) (u : A → ℝ) :
    |p.mean u - q.mean u| ≤ (∑ x, |u x|) * dist p.mass q.mass := by
  rw [mean, mean, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [← sub_mul, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left ((Real.dist_eq _ _).symm.trans_le
    (dist_le_pi_dist p.mass q.mass x)) (abs_nonneg _)

private theorem inv_root_diff {c x y : ℝ} (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y) :
    |(Real.sqrt x)⁻¹ - (Real.sqrt y)⁻¹| ≤
      (Real.sqrt c * Real.sqrt c * Real.sqrt c)⁻¹ * |x - y| := by
  have hc' := Real.sqrt_pos.mpr hc
  have hx' := Real.sqrt_pos.mpr (hc.trans_le hx)
  have hy' := Real.sqrt_pos.mpr (hc.trans_le hy)
  have he : ((Real.sqrt x)⁻¹ - (Real.sqrt y)⁻¹) *
      (Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y)) = y - x := by
    calc
      _ = (Real.sqrt y)^2 - (Real.sqrt x)^2 := by field_simp; ring
      _ = _ := by rw [Real.sq_sqrt (hc.le.trans hy), Real.sq_sqrt (hc.le.trans hx)]
  rw [le_inv_mul_iff₀ (by positivity), mul_comm]
  have hl := Real.sqrt_le_sqrt hx
  have hr := Real.sqrt_le_sqrt hy
  have hd : Real.sqrt c * Real.sqrt c * Real.sqrt c ≤
      Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y) :=
    mul_le_mul (mul_le_mul hl hr hc'.le hx'.le) (hl.trans (le_add_of_nonneg_right hy'.le))
      hc'.le (mul_pos hx' hy').le
  refine (mul_le_mul_of_nonneg_left hd (abs_nonneg _)).trans_eq ?_
  rw [← abs_of_pos (show 0 < Real.sqrt x * Real.sqrt y * (Real.sqrt x + Real.sqrt y) by
    positivity), ← abs_mul, he, abs_sub_comm]

def normalizedCos (p : Law A) (u v : A → ℝ) : ℝ :=
  p.mean (fun x => Real.cos ((Real.sqrt (p.mean u))⁻¹ * v x))

theorem normalizedCos_lipschitz (u v : A → ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p q : Law A, c ≤ p.mean u → c ≤ q.mean u →
      dist (p.normalizedCos u v) (q.normalizedCos u v) ≤ K * dist p.mass q.mass := by
  let h := (Real.sqrt c * Real.sqrt c * Real.sqrt c)⁻¹
  have hh : 0 ≤ h := by unfold h; positivity
  let L := ∑ x, |u x|
  let M := ∑ x, |v x|
  have hL : 0 ≤ L := by unfold L; positivity
  have hM : 0 ≤ M := by unfold M; positivity
  refine ⟨Fintype.card A + M * (h * L), by positivity, ?_⟩
  intro p q hp hq
  let F := fun (a : Law A) (x : A) => Real.cos ((Real.sqrt (a.mean u))⁻¹ * v x)
  let δ := dist p.mass q.mass
  have h₁ : |p.mean (F p) - q.mean (F p)| ≤ Fintype.card A * δ := by
    apply (p.mean_distance q (F p)).trans
    apply mul_le_mul_of_nonneg_right _ dist_nonneg
    simpa using Finset.sum_le_sum (s := Finset.univ) (f := fun x => |F p x|)
      (g := fun _ => (1 : ℝ)) (fun _ _ => Real.abs_cos_le_one _)
  have h₂ : |q.mean (F p) - q.mean (F q)| ≤ M * (h * L) * δ := by
    rw [← q.mean_sub]
    apply q.abs_mean_bound
    intro x
    have hm : |v x| ≤ M := Finset.single_le_sum (f := fun y => |v y|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
    have ht := (inv_root_diff hc hp hq).trans
      (mul_le_mul_of_nonneg_left (p.mean_distance q u) hh)
    refine (Real.abs_cos_sub_cos_le _ _).trans ?_
    rw [← sub_mul, abs_mul, mul_comm, mul_assoc M, mul_assoc h]
    exact mul_le_mul hm ht (abs_nonneg _) hM
  rw [Real.dist_eq, add_mul]
  exact (abs_sub_le _ (q.mean (F p)) _).trans (add_le_add h₁ h₂)

end UniqueCFT.Report.Law
end
