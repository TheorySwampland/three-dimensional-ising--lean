module

public import NonGaussianQFT.Fold.Basic
public import NonGaussianQFT.Fold.Switch
public import NonGaussianQFT.Current.Avoid

/-! The law of sites connected to the plane in the folded vacuum. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent

open Classical
open scoped BigOperators

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

namespace FoldedGraph

variable (M : FoldedGraph V E)

/-- Expectations of functions of the attached set, including the plane.
Outside the closed positive half the set is empty. -/
def attach (F : Finset V → ℝ) : ℝ :=
  M.half.fold M.plane M.front 0 0
    (fun n m => F (M.half.reached (occupied n ∪ occupied m) M.plane)) / M.vacuum

/-- The joint weight of a pin and avoidance of the marks. -/
def pinAvoid (W : Finset V) (x : V) : ℝ :=
  M.attach fun A => if x ∈ A ∧ Disjoint A W then 1 else 0

/-- The contribution to a pair from mark clusters strictly on the positive side. -/
def restricted (W : Finset V) (x y : V) : ℝ :=
  ∑ U ∈ M.side.powerset with W ⊆ U,
    M.full.vacancy Finset.univ W U * M.full.corrIn (Finset.univ \ U) x (M.flip y)

def escape (W : Finset V) : ℝ :=
  1 - ∑ U ∈ M.side.powerset with W ⊆ U, M.full.vacancy Finset.univ W U

theorem attach_one : M.attach (fun _ => 1) = 1 := by
  unfold attach
  rw [Graph.fold_const_one, ← M.vacuum_eq, div_self M.vacuum_pos.ne']

theorem attach_const (r : ℝ) : M.attach (fun _ => r) = r := by
  calc
    _ = M.attach (fun _ => 1) * r := by
      simp only [attach, Graph.fold, Graph.two, div_mul_eq_mul_div, Finset.sum_mul,
        mul_one]
    _ = r := by rw [M.attach_one, one_mul]

theorem attach_mono {F G : Finset V → ℝ}
    (h : ∀ A, F A ≤ G A) : M.attach F ≤ M.attach G := by
  unfold attach Graph.fold Graph.two
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ =>
    Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
      mul_le_mul_of_nonneg_left (h _) ?_) M.vacuum_pos.le
  exact mul_nonneg (M.half.mass_nonneg _ _ _) (M.half.mass_nonneg _ _ _)

theorem attach_add (F G : Finset V → ℝ) :
    M.attach (fun A => F A + G A) = M.attach F + M.attach G := by
  simp only [attach, Graph.fold, Graph.two, mul_add, Finset.sum_add_distrib, add_div]

theorem attach_mul (F : Finset V → ℝ) (c : ℝ) :
    M.attach (fun A => F A * c) = M.attach F * c := by
  simp only [attach, Graph.fold, Graph.two, div_mul_eq_mul_div, Finset.sum_mul, mul_assoc]

theorem attach_sum {ι : Type} (S : Finset ι) (F : ι → Finset V → ℝ) :
    M.attach (fun A => ∑ i ∈ S, F i A) = ∑ i ∈ S, M.attach (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [M.attach_const]
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi, M.attach_add, ih]

omit [Fintype V] in
theorem vertex_supported {x : V} {S : Finset V} (hx : x ∈ S) :
    SupportedIn (Current.vertex x) S := by
  intro y hy
  exact Pi.single_eq_of_ne (show y ≠ x by rintro rfl; contradiction) _

theorem vertex_comp_flip (y : V) :
    Current.vertex y ∘ M.flip = Current.vertex (M.flip y) := by
  funext x
  have he : M.flip x = y ↔ x = M.flip y := by
    constructor
    · intro h
      rw [← h, M.invol]
    · rintro rfl
      exact M.invol y
  simp [Function.comp_apply, Current.vertex, Pi.single_apply, he]

theorem seam_pair {S T : Finset V} (hS : S ⊆ M.side) (hT : T ⊆ M.side) {x y : V}
    (hx : x ∈ S) (hy : y ∈ T) :
    M.half.seam M.plane (S ∪ M.plane) (T ∪ M.plane) (Current.vertex x) (Current.vertex y) =
      M.full.Z (M.both S T) (pair x (M.flip y)) := by
  rw [← M.join _ hS _ hT _ _ (vertex_supported hx) (vertex_supported hy), M.vertex_comp_flip]
  rfl

theorem seam_same {S T : Finset V} (hS : S ⊆ M.side) (hT : T ⊆ M.side) {x y : V}
    (hx : x ∈ S) (hy : y ∈ S) :
    M.half.seam M.plane (S ∪ M.plane) (T ∪ M.plane) (pair x y) 0 =
      M.full.Z (M.both S T) (pair x y) := by
  rw [← M.join _ hS _ hT _ _ (supportedIn_pair hx hy) (supportedIn_zero _),
    show (0 : Source V) ∘ M.flip = 0 from rfl, add_zero]
  rfl

/-- Switching on the first connection to the plane turns an attachment
probability into the two-point function at reflected sites. -/
theorem attach_pin {x : V} (hx : x ∈ M.side) :
    M.attach (fun A => if x ∈ A then 1 else 0) = M.pairValue x (M.flip x) := by
  unfold attach front
  rw [Graph.fold_zero_reached_eq_seam, M.seam_pair (Finset.Subset.refl _)
    (Finset.Subset.refl _) hx hx, M.both_side]
  rfl

end FoldedGraph
end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent
end
