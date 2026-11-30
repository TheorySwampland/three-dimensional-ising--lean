module

public import NonzeroQFT.EuclideanLattice

/-! Coordinate-plane quarter turns preserve the joint moment at every positive mesh. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open OsterwalderSchraderAxiom MeasureTheory

private def swapCoordinate (i j : Fin 3) : Site ≃ Site where
  toFun x k := x (Equiv.swap i j k)
  invFun x k := x (Equiv.swap i j k)
  left_inv x := funext fun k => by simp
  right_inv x := funext fun k => by simp

private theorem swapCoordinate_mem_box (i j : Fin 3) (r : ℕ) (x : Site) :
    swapCoordinate i j x ∈ box r ↔ x ∈ box r := by
  simp only [box, Fintype.mem_piFinset]
  change (∀ k, x (Equiv.swap i j k) ∈ _) ↔ (∀ k, x k ∈ _)
  constructor
  · intro h k
    simpa using h (Equiv.swap i j k)
  · intro h k
    exact h _

private theorem swapCoordinate_single (i j k : Fin 3) (t : ℤ) :
    swapCoordinate i j (Pi.single k t) = Pi.single (Equiv.swap i j k) t := by
  funext l
  change (Pi.single k t : Site) (Equiv.swap i j l) = (Pi.single (Equiv.swap i j k) t : Site) l
  simp only [Pi.single_apply, Equiv.swap_apply_eq_iff]

private theorem tupleMoment_swapCoordinate (ν : CriticalState) {n : ℕ} (z : Fin n → Site)
    (i j : Fin 3) :
    (∫ σ, ∏ k, spinValue σ (swapCoordinate i j (z k)) ∂ν.val.toMeasure) =
      ∫ σ, ∏ k, spinValue σ (z k) ∂ν.val.toMeasure := by
  refine ν.property.tupleMoment_relabel (swapCoordinate i j) (swapCoordinate_mem_box i j) ?_ z
  intro r σ
  refine weight_eq_of_neighborPerm (swapCoordinate i j) (Equiv.swap i j) ?_
    (swapCoordinate_mem_box i j r) criticalBeta σ
  intro x k
  left
  rw [← swapCoordinate_single i j k 1]
  exact ⟨rfl, rfl⟩

/-- A simultaneous coordinate-plane quarter turn preserves the joint cutoff moment. -/
theorem cutoffJointMoment_quarterTurn (ν : CriticalState) (p : NormalizationProbe)
    {a : ℝ} (ha : 0 < a) {n : ℕ} (i j : Fin 3) (hij : i ≠ j) (f g : Test 2 n)
    (hfg : ∀ x, g x = f (fun k => Function.update (Function.update (x k) i (-x k j)) j (x k i))) :
    cutoffJointMoment ν p a n g = cutoffJointMoment ν p a n f := by
  refine cutoffJointMoment_reindex ν p ha ((swapCoordinate i j).trans (reflectSite i)) ?_ f g ?_
  · intro z
    exact (ν.tupleMoment_reflect (fun k => swapCoordinate i j (z k)) i).trans
      (tupleMoment_swapCoordinate ν z i j)
  · intro z
    rw [hfg]
    congr 1
    funext k l
    simp only [Equiv.trans_apply, reflectSite_apply]
    by_cases hli : l = i
    · subst l
      simp [Function.update_of_ne hij, latticePoint, swapCoordinate, mul_neg]
    by_cases hlj : l = j
    · subst l
      simp [Function.update_of_ne hij.symm, latticePoint, swapCoordinate]
    simp [Function.update_of_ne hli, Function.update_of_ne hlj, latticePoint, swapCoordinate,
      Equiv.swap_apply_of_ne_of_ne hli hlj]

end ConstructiveQFT.Model.Ising3D.ScalingLimit
