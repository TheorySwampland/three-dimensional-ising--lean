module

public import UniqueCFT.Geometry.Polygon.Parameter
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! Joint Borel membership in the family of rounded polygons. The
compact set of centers is normalized to unit side length before taking
an arbitrary union of open tests. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Polygon

open Set Real Metric
open scoped Topology

variable {n : ℕ} {l r : ℝ} {z : ℂ}

theorem core_scale (hl : 0 ≤ l) (hz : z ∈ core n 1) : l • z ∈ core n l := by
  obtain ⟨x,hx,rfl⟩ := hz
  refine ⟨l • x,⟨?_,?_⟩,map_smul (centerMap n) _ _⟩
  · intro i
    change -l ≤ l * x i
    simpa using mul_le_mul_of_nonneg_left (show -1 ≤ x i from hx.1 i) hl
  · intro i
    exact mul_nonpos_of_nonneg_of_nonpos hl (hx.2 i)

theorem core_unscale (hn : 0 < n) (hz : z ∈ core n l) :
    0 ≤ l ∧ ∃ w ∈ core n 1, l • w = z := by
  obtain ⟨x,hx,rfl⟩ := hz
  have hl : 0 ≤ l := neg_nonpos.mp ((hx.1 ⟨0,hn⟩).trans (hx.2 _))
  refine ⟨hl,?_⟩
  rcases hl.eq_or_lt with h | h
  · subst l
    have he : x = 0 := le_antisymm hx.2 (fun i => by simpa using (show -(0:ℝ) ≤ x i from hx.1 i))
    exact ⟨0,core_zero hn zero_le_one, by rw [he,map_zero,smul_zero]⟩
  · refine ⟨l⁻¹ • centerMap n x,?_,smul_inv_smul₀ h.ne' _⟩
    refine ⟨l⁻¹ • x,⟨?_,?_⟩,map_smul (centerMap n) _ _⟩
    · intro i
      change -1 ≤ l⁻¹ * x i
      rw [← div_eq_inv_mul, le_div_iff₀ h, neg_one_mul]
      exact hx.1 _
    · intro i
      exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr h).le (hx.2 i)

theorem mem_rounded_iff (hn : 0 < n) :
    z ∈ rounded n l r ↔ 0 ≤ l ∧ ∃ w ∈ core n 1, dist z (l • w) < r := by
  rw [mem_rounded]
  constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨hl,w,hw,rfl⟩ := core_unscale hn hx
    exact ⟨hl,w,hw,h⟩
  · rintro ⟨hl,w,hw,h⟩
    exact ⟨_,core_scale hl hw,h⟩

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {L R : X → ℝ} {Z : X → ℂ}

theorem measurable_rounded (hn : 0 < n) (hl : Continuous L)
    (hr : Continuous R) (hz : Continuous Z) :
    MeasurableSet {x | Z x ∈ rounded n (L x) (R x)} := by
  simp only [mem_rounded_iff hn]
  change MeasurableSet ({x | 0 ≤ L x} ∩ {x | ∃ w ∈ core n 1, dist (Z x) (L x • w) < R x})
  refine (measurableSet_le (measurable_const (a := (0:ℝ))) hl.measurable).inter
    (IsOpen.measurableSet (isOpen_iff_mem_nhds.mpr ?_))
  rintro x ⟨w,hw,h⟩
  exact Filter.mem_of_superset
    ((isOpen_lt (hz.dist (hl.smul continuous_const)) hr).mem_nhds h)
    fun _ hy => ⟨w,hw,hy⟩

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem continuous_side (n : ℕ) {Q : X → ℝ} (hq : Continuous Q)
    (hr : Continuous R) : Continuous (fun x => side n (Q x) (R x)) :=
  continuous_const.mul (hq.sub hr)

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem continuous_radius (n : ℕ) (v : ℝ) {C : X → ℝ} (hc : Continuous C)
    (hr : Continuous R) : Continuous (fun x => radius n v (C x) (R x)) :=
  (continuous_const.mul hc).mul hr

end UniqueCFT.Geometry.Polygon
end
