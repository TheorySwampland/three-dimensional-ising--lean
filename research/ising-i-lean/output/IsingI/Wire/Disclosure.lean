module

public import IsingI.Wire.Basic
public import IsingI.Marked.Definition
public import NonGaussianQFT.Fold.Identity

/-! Exact disclosure of the set attached to the reflection plane.
A specified reached set allows the switching label to be chosen independently
of the parity sectors. -/

@[expose] public section
noncomputable section
namespace IsingI.Wire

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open RandomCurrent

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The unnormalized mass of a given set attached to the plane. -/
def block (g : Graph V E) (P D S : Finset V) (p q : Source V) : ℝ :=
  g.fold P D p q fun n m => if g.reached (occupied n ∪ occupied m) P = S then 1 else 0

theorem block_nonneg (g : Graph V E) (P D S : Finset V) (p q : Source V) :
    0 ≤ block g P D S p q := by
  refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (g.mass_nonneg _ _ _) (g.mass_nonneg _ _ _)) ?_
  dsimp only
  split <;> norm_num

/-- The mass partition is valid also for source sectors of zero weight. -/
theorem fold_disclose (g : Graph V E) {P D : Finset V} (hP : P ⊆ D)
    (p q : Source V) (F : Finset V → ℝ) :
    g.fold P D p q (fun n m => F (g.reached (occupied n ∪ occupied m) P)) =
      ∑ S ∈ D.powerset with P ⊆ S, block g P D S p q * F S := by
  unfold block Graph.fold
  simp only [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [g.two_reached_sum hP (p+t) (q+t) (fun S _ _ => F S)]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [Graph.two, Finset.sum_mul, mul_assoc, ite_mul, zero_mul, one_mul]

/-- Inside a fixed block containing y, the switch at y has no further
event constraint. -/
theorem block_switch (g : Graph V E) (P D : Finset V) {S : Finset V} {y : V}
    (hy : y ∈ S) (p q : Source V) :
    block g P D S p q = block g P D S (p + Current.vertex y) (q + Current.vertex y) := by
  have he (U : Finset E) :
      (if y ∈ g.reached U P then (if g.reached U P = S then (1 : ℝ) else 0) else 0) =
        (if g.reached U P = S then 1 else 0) := by
    by_cases h : g.reached U P = S <;> simp [h, hy]
  simpa only [block, he] using g.fold_switch_reached P D p q y
    (fun U => if g.reached U P = S then 1 else 0)

/-- On a block disjoint from both source supports, only the partition
functions in the complement depend on the sources. -/
theorem block_factor (g : Graph V E) {P D S : Finset V} (hP : P ⊆ S) (hS : S ⊆ D)
    {p q : Source V} (hp : SupportedIn p (D \ S)) (hq : SupportedIn q (D \ S)) :
    block g P D S p q = block g P S S 0 0 * (g.Z (D \ S) p * g.Z (D \ S) q) := by
  unfold block Graph.fold
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun t ht => ?_
  have htS := (mem_planeIndices.mp ht).mono hP
  simpa only [add_comm t p, add_comm t q, zero_add, Graph.two_const_one] using
    g.two_reached_factor_source hP hS htS hp htS hq (fun _ _ => 1)

variable (M : FoldedGraph V E)

/-- Mass of hitting the window, for a pair of prescribed sources. -/
def hit (H W : Finset V) (p q : Source V) : ℝ :=
  M.half.fold M.plane (H ∪ M.plane) p q (fun n m =>
    if ¬ Disjoint (M.half.reached (occupied n ∪ occupied m) M.plane) W then 1 else 0)

theorem hit_eq (H W : Finset V) (p q : Source V) :
    hit M H W p q =
      ∑ S ∈ (H ∪ M.plane).powerset with M.plane ⊆ S,
        if ¬ Disjoint S W then block M.half M.plane (H ∪ M.plane) S p q else 0 := by
  simpa only [hit, mul_ite, mul_one, mul_zero] using
    fold_disclose M.half (P := M.plane) (D := H ∪ M.plane) Finset.subset_union_right
      p q (fun S => if ¬ Disjoint S W then 1 else 0)

/-- Removing deleted vertices from the window does not change a hit. -/
theorem foldHit_inter (H : Finset V) {W : Finset V} (hw : W ⊆ M.side) :
    BoxHit.foldHit M H W = BoxHit.foldHit M H (W ∩ H) := by
  change hit M H W 0 0 / _ = hit M H (W ∩ H) 0 0 / _
  rw [hit_eq, hit_eq]
  congr 1
  refine Finset.sum_congr rfl fun S hS => ?_
  have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  have he : Disjoint S W ↔ Disjoint S (W ∩ H) := by
    refine ⟨fun h => h.mono_right Finset.inter_subset_left, fun h =>
      Finset.disjoint_left.mpr fun x hx hxw => Finset.disjoint_left.mp h hx ?_⟩
    exact Finset.mem_inter.mpr ⟨hxw,
      (Finset.mem_union.mp (hsub hx)).resolve_right (Finset.disjoint_left.mp M.disjoint (hw hxw))⟩
  simp only [he]

/-- Simultaneous switching sends the two even sectors of hits to the
two odd sectors, including all coincidences between the labels. -/
theorem sum_hit_eq (H W : Finset V) :
    (∑ A ∈ subs W 0, ∑ B ∈ subs W 0, hit M H W (src A) (src B)) =
      ∑ A ∈ subs W 1, ∑ B ∈ subs W 1, hit M H W (src A) (src B) := by
  let D := H ∪ M.plane
  let R := D.powerset.filter (fun S => M.plane ⊆ S)
  have expand (b : ZMod 2) :
      (∑ A ∈ subs W b, ∑ B ∈ subs W b, hit M H W (src A) (src B)) =
        ∑ S ∈ R, ∑ A ∈ subs W b, ∑ B ∈ subs W b,
          if ¬ Disjoint S W then block M.half M.plane D S (src A) (src B) else 0 := by
    simp only [hit_eq]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [expand, expand]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h : Disjoint S W
  · simp [h]
  obtain ⟨y, hy, hw⟩ := Finset.not_disjoint_iff.mp h
  simp only [ite_eq_left h]
  let F := block M.half M.plane D S
  calc
    _ = ∑ A ∈ subs W 0, ∑ B ∈ subs W 0,
          F (src A + Current.vertex y) (src B + Current.vertex y) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          block_switch _ _ _ hy _ _
    _ = ∑ A ∈ subs W 0, ∑ B ∈ subs W 1, F (src A + Current.vertex y) (src B) :=
        Finset.sum_congr rfl fun A _ => sum_toggle hw (F (src A + Current.vertex y))
    _ = _ := sum_toggle hw (fun p => ∑ B ∈ subs W 1, F p (src B))

end IsingI.Wire
end
