module

public import NonzeroQFT.SelectionSupport
import NonzeroQFT.ContactWickRadius

/-! A smooth minorant and a finite support controlled by displacements.
The centre of a positive region need not be a point of any of the grids. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open OsterwalderSchraderAxiom
open scoped Topology

/-- A probe used as a test, without changing the field units. -/
structure SmallWindow (p : NormalizationProbe) : Prop where
  compact : HasCompactSupport (p.test : Point 2 → ℝ)
  le_one : ∀ x, p.test x ≤ 1
  close : ∀ x y, p.test x ≠ 0 → p.test y ≠ 0 → dist x y ≤ 1

/-- Every nonzero nonnegative real Schwartz function dominates a nonzero
smooth window of diameter at most one. -/
theorem exists_smallWindow_le (f : RealTest) (hf : ∀ x, 0 ≤ f x) (hne : f ≠ 0) :
    ∃ p : NormalizationProbe, SmallWindow p ∧ ∀ x, p.test x ≤ f x := by
  have hex : ∃ x, f x ≠ 0 := by
    by_contra! h
    exact hne (SchwartzMap.ext h)
  obtain ⟨x, hx⟩ := hex
  have hx' := lt_of_le_of_ne (hf x) hx.symm
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min hx' zero_lt_one)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    ((f.continuous.tendsto x).eventually_const_lt (hδ'.trans_le (min_le_left ..)))
  let R := min r (1/2)
  have hR : 0 < R := lt_min hr (by norm_num)
  let b : ContDiffBump x := ⟨R/2, R, half_pos hR, half_lt_self hR⟩
  let g : RealTest := δ • (b.hasCompactSupport.toSchwartzMap b.contDiff : RealTest)
  have hg (y) : g y = δ * b y := rfl
  have hsmall (y) (hy : g y ≠ 0) : dist y x < R := by
    have hm : y ∈ Function.support b := fun h => hy (by rw [hg, h, mul_zero])
    rwa [b.support_eq, Metric.mem_ball] at hm
  have hgδ (y) : g y ≤ δ := by
    rw [hg]
    exact mul_le_of_le_one_right hδ.le b.le_one
  have hg0 : g ≠ 0 := by
    intro h
    have he := congrArg (fun u : RealTest => u x) h
    change g x = 0 at he
    rw [hg, b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le), mul_one] at he
    exact hδ.ne' he
  refine ⟨⟨g, fun y => mul_nonneg hδ.le (b.nonneg' y), hg0⟩,
    ⟨?_, fun y => (hgδ y).trans (hδ'.le.trans (min_le_right ..)), ?_⟩, ?_⟩
  · exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x R)
      fun y hy => Metric.mem_closedBall.mpr (hsmall y hy).le
  · intro y z hy hz
    have hR' : R ≤ 1/2 := min_le_right ..
    exact (dist_triangle_right y z x).trans
      (by linarith only [hsmall y hy, hsmall z hz, hR'])
  · intro y
    by_cases h : g y = 0
    · exact h.le.trans (hf y)
    exact (hgδ y).trans (hball y (Metric.mem_ball.mpr
      ((hsmall y h).trans_le (min_le_left ..)))).le

/-- Keep just the nonzero weights. The difference of any two contributing
sites is in the single box where the bubble bound is known. -/
theorem SmallWindow.lattice_support {p : NormalizationProbe} (hw : SmallWindow p)
    {N : ℕ} (hN : 0 < N) :
    ∃ S : Finset Site, (∀ x ∉ S, p.test (latticePoint (N : ℝ)⁻¹ x) = 0) ∧
      ∀ x ∈ S, ∀ y ∈ S, y - x ∈ box N := by
  classical
  obtain ⟨R, hR⟩ := exists_box_of_hasCompactSupport (inv_pos.mpr (Nat.cast_pos.mpr hN))
    hw.compact
  refine ⟨(box R).filter (fun x => p.test (latticePoint (N : ℝ)⁻¹ x) ≠ 0), ?_, ?_⟩
  · intro x hx
    by_contra h
    exact hx (Finset.mem_filter.mpr ⟨by_contra fun hn => h (hR x hn), h⟩)
  · intro x hx y hy
    have hd := hw.close _ _ (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
    simpa only [one_mul, Nat.floor_natCast] using sub_mem_box_of_latticePoint_dist_le hN hd

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
