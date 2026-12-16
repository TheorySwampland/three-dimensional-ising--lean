module

public import UniqueCFT.Lattice.Report.Row
import Mathlib.Tactic.FieldSimp

/-! Two approximate conditional decompositions yield a density estimate
on the full microscopic records. The contractions are in sum of absolute
values, without the convention-dependent factor one half. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

variable {X Y U V : Type*} [Fintype X] [Fintype Y] [Fintype U] [Fintype V]

def variation (P Q : X → Y → ℝ) : ℝ := ∑ x, ∑ y, |P x y - Q x y|

theorem variation_triangle (P Q R : X → Y → ℝ) :
    variation P R ≤ variation P Q + variation Q R := by
  simp only [variation, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
    abs_sub_le (P x y) (Q x y) (R x y)

theorem variation_swap (P Q : X → Y → ℝ) :
    variation P Q = variation (fun y x => P x y) (fun y x => Q x y) := Finset.sum_comm

/-- Sample x using a conditional law indexed by u, leaving y untouched. -/
def bridge (R : U → Law X) (M : U → Y → ℝ) (x : X) (y : Y) : ℝ :=
  ∑ u, (R u).mass x * M u y

/-- Defect from the conditional product specified by R and M. -/
def defect (J : X → U → Y → ℝ) (R : U → Law X) (M : U → Y → ℝ) : ℝ :=
  ∑ x, ∑ y, ∑ u, |J x u y - (R u).mass x * M u y|

theorem variation_bridge (R : U → Law X) (M : U → Y → ℝ) (J : X → U → Y → ℝ)
    {P : X → Y → ℝ} (hp : ∀ x y, ∑ u, J x u y = P x y) :
    variation P (bridge R M) ≤ defect J R M := by
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  rw [← hp, bridge, ← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

theorem bridge_contraction (R : U → Law X) (M N : U → Y → ℝ) :
    variation (bridge R M) (bridge R N) ≤ variation M N := by
  unfold variation bridge
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  refine le_trans (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
    Finset.abs_sum_le_sum_abs _ _) ?_
  simp_rw [abs_mul, abs_of_pos (Law.positive _ _)]
  conv_lhs =>
    arg 2
    ext x
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro u _
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, Law.total, one_mul, le_refl]

/-- The true pair table represented in density coordinates. -/
def weighted (p : Law X) (q : Law Y) (W : X × Y → ℝ) (x : X) (y : Y) : ℝ :=
  p.mass x * q.mass y * W (x, y)

theorem variation_weighted (p : Law X) (q : Law Y) (W W' : X × Y → ℝ) :
    variation (weighted p q W) (weighted p q W') =
      (p.pair q).mean (fun z => |W z - W' z|) := by
  rw [Law.pair_mean]
  simp only [variation, weighted, ← mul_sub, abs_mul, abs_of_pos (Law.positive _ _),
    Law.mean, Finset.mul_sum, mul_assoc]

/-- Double reconstruction of the newer pair table is exactly averaging
its density against the two new report kernels. -/
theorem bridge_weighted (p : Law X) (q : Law Y) (T : X → Law U) (S : Y → Law V)
    (K : U × V → ℝ) :
    bridge (p.posterior T) (fun u y => bridge (q.posterior S)
      (fun v w => weighted (p.bind T) (q.bind S) K w v) y u) =
        weighted p q (fun z => (separate T S z).mean K) := by
  funext x y
  simp only [bridge, weighted, separate, Law.mean, Law.pair, Fintype.sum_prod_type,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [Law.posterior_mass, Law.posterior_mass]
  have hu := (p.bind T).positive u
  have hv := (q.bind S).positive v
  field_simp

/-- The microscopic part of the argument uses just the two defects,
even when the new reports are measured on larger regions. -/
theorem reconstruction_bound (p : Law X) (q : Law Y) (T : X → Law U) (S : Y → Law V)
    (W : X × Y → ℝ) (K : U × V → ℝ) (M : U → Y → ℝ)
    (J : X → U → Y → ℝ) (L : Y → V → U → ℝ)
    (hJ : ∀ x y, ∑ u, J x u y = weighted p q W x y)
    (hL : ∀ y u, ∑ v, L y v u = M u y) :
    (p.pair q).mean (fun z => |W z - (separate T S z).mean K|) ≤
      defect J (p.posterior T) M +
        defect L (q.posterior S) (fun v u => weighted (p.bind T) (q.bind S) K u v) := by
  rw [← variation_weighted, ← bridge_weighted]
  apply (variation_triangle _ (bridge (p.posterior T) M) _).trans
  apply add_le_add (variation_bridge _ _ _ hJ)
  refine (bridge_contraction _ _ _).trans ?_
  rw [variation_swap]
  exact variation_bridge _ _ _ hL

end UniqueCFT.Report
end
