module

public import UniqueCFT.Analysis.Coupling.Sequence
public import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Continuity partitions for countably many readings

A common dense sequence of thresholds avoids all atoms in all
coordinates. Finite arrays of comparisons give continuity sets, and
eventual agreement of growing arrays implies coordinatewise convergence.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Coupling

open MeasureTheory Filter Set TopologicalSpace
open scoped Topology

/-- All coordinates share the same family of null-boundary cuts. -/
theorem exists_cuts (μ : Measure (ℕ → ℝ)) [IsProbabilityMeasure μ] :
    ∃ c : ℕ → ℝ, Dense (range c) ∧ ∀ i j : ℕ, μ {x | x i = c j} = 0 := by
  let A := ⋃ i : ℕ, {t : ℝ | 0 < μ {x | x i = t}}
  have hc : A.Countable := countable_iUnion fun i =>
    Measure.countable_meas_level_set_pos (measurable_pi_apply i)
  have hd : Dense Aᶜ := hc.dense_compl ℝ
  have : Nonempty ↥(Aᶜ) := hd.nonempty.to_subtype
  obtain ⟨c, h⟩ := exists_dense_seq ↥(Aᶜ)
  refine ⟨fun n => (c n).val, (denseRange_subtypeVal.mpr hd).comp h continuous_subtypeVal,
    fun i j => ?_⟩
  exact nonpos_iff_eq_zero.mp (not_lt.mp fun h => (c j).property (mem_iUnion.mpr ⟨i, h⟩))

/-- Comparisons of the first m readings with the first m thresholds. -/
def cuts (c : ℕ → ℝ) (m : ℕ) (x : ℕ → ℝ) (i j : Fin m) : Bool :=
  if x i.val < c j.val then true else false

theorem measurable_cuts (c : ℕ → ℝ) (m : ℕ) : Measurable (cuts c m) := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  exact Measurable.ite (measurableSet_lt (measurable_pi_apply i.val) measurable_const)
    measurable_const measurable_const

variable {c : ℕ → ℝ} {x : ℕ → ℝ}

theorem cuts_locally_constant (hx : ∀ i j : ℕ, x i ≠ c j) (m : ℕ) :
    ∀ᶠ y in 𝓝 x, cuts c m y = cuts c m x := by
  have h (i j : Fin m) : ∀ᶠ y in 𝓝 x, cuts c m y i j = cuts c m x i j := by
    rcases (hx i.val j.val).lt_or_gt with h | h
    · filter_upwards [((continuous_apply i.val).tendsto x).eventually_lt_const h] with y hy
      simp [cuts, h, hy]
    · filter_upwards [((continuous_apply i.val).tendsto x).eventually_const_lt h] with y hy
      simp [cuts, not_lt.mpr h.le, not_lt.mpr hy.le]
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (h i)] with y hy
  exact funext fun i => funext (hy i)

theorem cuts_frontier {μ : Measure (ℕ → ℝ)}
    (hc : ∀ i j : ℕ, μ {x | x i = c j} = 0) (m : ℕ) (w : Fin m → Fin m → Bool) :
    μ (frontier (part (cuts c m) w)) = 0 := by
  refine measure_mono_null ?_ (measure_iUnion_null fun i => measure_iUnion_null (hc i))
  intro x hx
  by_contra hn
  have he := cuts_locally_constant (c := c) (x := x)
    (fun i j h => hn (mem_iUnion₂.mpr ⟨i, j, h⟩)) m
  obtain ⟨y, hy, hyx⟩ := ((mem_closure_iff_frequently.mp hx.1).and_eventually he).exists
  exact hx.2 (mem_interior_iff_mem_nhds.mpr (he.mono fun z hz =>
    show cuts c m z = w from hz.trans (hyx.symm.trans hy)))

theorem tendsto_of_cuts (hc : Dense (range c)) {u : ℕ → ℕ → ℝ}
    (h : ∀ᶠ n in atTop, cuts c n (u n) = cuts c n x) (i : ℕ) :
    Tendsto (fun n => u n i) atTop (𝓝 (x i)) := by
  have htest (j : ℕ) : ∀ᶠ n in atTop, u n i < c j ↔ x i < c j := by
    filter_upwards [h, eventually_gt_atTop i, eventually_gt_atTop j] with n hn hi hj
    have he := congrFun (congrFun hn ⟨i, hi⟩) ⟨j, hj⟩
    simpa [cuts] using he
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨_, ⟨j, rfl⟩, h₁, h₂⟩ := hc.exists_between ha
    exact (htest j).mono fun n hn => h₁.trans_le (not_lt.mp fun ht => h₂.not_gt (hn.mp ht))
  · intro b hb
    obtain ⟨_, ⟨j, rfl⟩, h₁, h₂⟩ := hc.exists_between hb
    exact (htest j).mono fun n hn => (hn.mpr h₁).trans h₂

end UniqueCFT.Coupling

end
