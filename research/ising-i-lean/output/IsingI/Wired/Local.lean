module

public import IsingI.Wired.Field
public import IsingI.Wired.Density
public import IsingI.Wired.Restriction
public import IsingI.Wall.Grid
public import IsingI.Harnack.Graph

/-! Control a source-free neighborhood by the critical plus-boundary arm.
The finite domain can have arbitrary holes, including inside the box. -/

@[expose] public section
noncomputable section
namespace IsingI

open ConstructiveQFT.Model.Ising3D.ScalingLimit

namespace Wall

/-- The two orientations together count exactly the six signed steps. -/
theorem J_add_transpose (T : Finset Site) (x y : ↥T) :
    J T y x + J T x y =
      ∑ d : Fin 3 × Bool, if y.val = x.val + signedCoordinateStep d then criticalBeta else 0 := by
  rw [J, J, add_comm, ← Finset.sum_add_distrib, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : y.val = x.val + Pi.single i (-1) ↔ x.val = y.val + Pi.single i 1 := by
    rw [Pi.single_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq, eq_comm]
  simp [signedCoordinateStep, he]

/-- Each neighbor in the deleted region contributes at most one crossing
bond. Missing neighbors need no extra term. -/
theorem exterior_coupling_le (T : Finset Site) (o : Site) {n : ℕ} (x : ↥T)
    (hx : x.val - o ∈ box n) :
    (∑ y : ↥T, if y.val - o ∈ box n then 0 else J T y x + J T x y) ≤
      boundaryField n ⟨x.val - o, hx⟩ := by
  let B := Finset.univ.filter fun y : ↥T => y.val - o ∉ box n
  let u : ↥(box n) := ⟨x.val - o, hx⟩
  have he : (∑ y : ↥T, if y.val - o ∈ box n then 0 else J T y x + J T x y) =
      ∑ y ∈ B, (J T y x + J T x y) := by simp [B, Finset.sum_filter, ite_not]
  rw [he, boundaryField, Finset.sum_apply]
  simp_rw [J_add_transpose]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun d _ => ?_
  by_cases hex : ∃ y ∈ B, y.val = x.val + signedCoordinateStep d
  · obtain ⟨y, hy, hyx⟩ := hex
    have heq : y.val - o = u.val + signedCoordinateStep d := by
      change _ = (x.val - o) + _
      rw [hyx, sub_add_eq_add_sub]
    have hface : u.val d.1 = (if d.2 then (n : ℤ) else -(n : ℤ)) := by
      by_contra hne
      exact (Finset.mem_filter.mp hy).2 (by rw [heq]; exact (step_mem_iff u d).mpr hne)
    rw [Finset.sum_eq_single_of_mem y hy]
    · change _ ≤ faceField n d u
      rw [ite_eq_left hyx, faceField, ite_eq_left hface]
    · intro z _ hzy
      exact ite_eq_right fun hz => hzy (Subtype.ext (hz.trans hyx.symm))
  · rw [Finset.sum_eq_zero]
    · exact faceField_nonneg n d u
    · intro y hy
      exact ite_eq_right fun heq => hex ⟨y, hy, heq⟩

/-- The interior of the domain translates into the free sites of the
plus box. All exterior spins can be pinned to plus before embedding. -/
theorem mean_le_wiredArm (T : Finset Site) (x : ↥T) (r : ℕ) (hr : 0 < r)
    (H : ↥T → ℝ) (hH : 0 ≤ H)
    (hs : ∀ y : ↥T, latticeRadius (y.val - x.val) < r → H y = 0) :
    DSS.mean (J T) H x ≤ wiredArm r := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  let I (y : ↥T) := y.val - x.val ∈ box n
  let e (y : ↥T) (hy : I y) : ↥(box n) := ⟨y.val - x.val, hy⟩
  have hx : I x := by simp [I, box, Fintype.mem_piFinset]
  have he : e x hx = center n := Subtype.ext (sub_self _)
  rw [← mean_boundaryField, ← he]
  refine mean_le_of_pin_exterior (J_nonneg _) (boundaryField_nonneg n) (J_nonneg _) hH
    I e ?_ ?_ ?_ x hx
  · intro i j hi hj hij
    exact Subtype.ext (by simpa [e] using congrArg Subtype.val hij)
  · intro i j hi hj
    unfold J
    refine Finset.sum_le_sum fun a _ => ?_
    simp [e, sub_add_eq_add_sub]
  · intro i hi
    rw [hs i (Nat.lt_succ_of_le (mem_box_iff_latticeRadius_le.mp hi)), zero_add]
    exact exterior_coupling_le T x.val i hi

end Wall

theorem grid_coupling_eq_wall (T : Finset Site) :
    Harnack.coupling (Grid.graph T) = Wall.J T := by
  rw [Wall.J_eq]
  have he : (Grid.graph T).edges Finset.univ = Finset.univ := by ext; simp
  funext x y
  rw [RandomCurrent.Graph.fieldCoupling, he]
  rfl

/-- The corresponding bound in the directed-coupling presentation of the
labelled random-current graph of the finite domain. -/
theorem mean_le_wiredArm (T : Finset Site) (x : ↥T) (r : ℕ) (hr : 0 < r)
    (H : ↥T → ℝ) (hH : 0 ≤ H)
    (hs : ∀ y : ↥T, latticeRadius (y.val - x.val) < r → H y = 0) :
    DSS.mean (Harnack.coupling (Grid.graph T)) H x ≤ wiredArm r := by
  rw [grid_coupling_eq_wall]
  exact Wall.mean_le_wiredArm T x r hr H hH hs

/-- The absolute-value Griffiths comparison also allows arbitrary signed
sources beyond the source-free neighborhood. -/
theorem abs_mean_le_wiredArm (T : Finset Site) (x : ↥T) (r : ℕ) (hr : 0 < r)
    (H : ↥T → ℝ) (hs : ∀ y : ↥T, latticeRadius (y.val - x.val) < r → H y = 0) :
    |DSS.mean (Harnack.coupling (Grid.graph T)) H x| ≤ wiredArm r := by
  refine le_trans ?_ (mean_le_wiredArm T x r hr (fun i => |H i|) (fun i => abs_nonneg _)
    (fun i hi => by rw [hs i hi, abs_zero]))
  exact Barrier.abs_mean_le (fun i j =>
    (abs_of_nonneg (Harnack.coupling_nonneg (Grid.graph T) i j)).le) (fun _ => le_rfl) x

/-- The same constant works for every record, finite domain and exterior
field. In particular it is independent of the strength used to pin a set. -/
theorem WiredRecordBound.meanBound {ν : CriticalState} {δ : ℝ} (h : WiredRecordBound ν δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ r : ℕ, IsBubbleRecord ν δ r →
      ∀ (T : Finset Site) (x : ↥T) (H : ↥T → ℝ),
        (∀ y : ↥T, latticeRadius (y.val - x.val) < r → H y = 0) →
        |DSS.mean (Harnack.coupling (Grid.graph T)) H x| ≤ K * Real.sqrt (BoxHit.density ν r) := by
  obtain ⟨K, hK, hk⟩ := h.densityBound
  exact ⟨K, hK, fun r hr T x H hs =>
    (abs_mean_le_wiredArm T x r hr.pos H hs).trans (hk r hr)⟩

end IsingI
end
