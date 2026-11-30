module

public import NonzeroQFT.EuclideanCutoff
public import NonzeroQFT.EuclideanLatticeOrthogonal
public import NonzeroQFT.EuclideanLatticeTranslation

/-! Translation, coordinate reflections, and coordinate swaps preserve the actual
joint cutoff moment of a critical free state. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open OsterwalderSchraderAxiom

/-- At a fixed mesh, translation by any mesh lattice vector preserves every joint moment. -/
theorem cutoffJointMoment_lattice_translate (ν : CriticalState) (p : NormalizationProbe)
    {a : ℝ} (ha : 0 < a) {n : ℕ} (d : Site) (f g : Test 2 n)
    (hfg : ∀ x, g x = f (fun i => x i + latticePoint a d)) :
    cutoffJointMoment ν p a n g = cutoffJointMoment ν p a n f := by
  apply cutoffJointMoment_reindex ν p ha (Equiv.addRight d) (fun z => ν.tupleMoment_translate z d)
  intro z
  rw [hfg]
  congr 1
  funext i j
  change a * (z i j : ℝ) + a * (d j : ℝ) = a * ((z i j + d j : ℤ) : ℝ)
  rw [Int.cast_add, mul_add]

/-- Central inversion is exact before taking any mesh limit. -/
theorem cutoffJointMoment_neg (ν : CriticalState) (p : NormalizationProbe)
    {a : ℝ} (ha : 0 < a) {n : ℕ} (f g : Test 2 n) (hfg : ∀ x, g x = f (-x)) :
    cutoffJointMoment ν p a n g = cutoffJointMoment ν p a n f := by
  apply cutoffJointMoment_reindex ν p ha (Equiv.neg Site) ν.tupleMoment_neg
  intro z
  rw [hfg]
  congr 1
  funext i j
  change -(a * (z i j : ℝ)) = a * ((-(z i j) : ℤ) : ℝ)
  rw [Int.cast_neg, mul_neg]

/-- Reflecting one coordinate preserves each joint cutoff functional. -/
theorem cutoffJointMoment_reflect (ν : CriticalState) (p : NormalizationProbe)
    {a : ℝ} (ha : 0 < a) {n : ℕ} (j : Fin 3) (f g : Test 2 n)
    (hfg : ∀ x, g x = f (fun i => Function.update (x i) j (-x i j))) :
    cutoffJointMoment ν p a n g = cutoffJointMoment ν p a n f := by
  apply cutoffJointMoment_reindex ν p ha (reflectSite j) (fun z => ν.tupleMoment_reflect z j)
  intro z
  rw [hfg]
  congr 1
  funext i k
  by_cases hk : k = j <;> simp [reflectSite, latticePoint, hk]

/-- Swapping the zeroth coordinate with any coordinate preserves each joint cutoff functional. -/
theorem cutoffJointMoment_swap (ν : CriticalState) (p : NormalizationProbe)
    {a : ℝ} (ha : 0 < a) {n : ℕ} (j : Fin 3) (f g : Test 2 n)
    (hfg : ∀ x, g x = f (fun i k => x i (Equiv.swap 0 j k))) :
    cutoffJointMoment ν p a n g = cutoffJointMoment ν p a n f := by
  exact cutoffJointMoment_reindex ν p ha (swapSite j) (fun z => ν.tupleMoment_swap z j) f g
    (fun z => hfg (fun i => latticePoint a (z i)))

end ConstructiveQFT.Model.Ising3D.ScalingLimit
