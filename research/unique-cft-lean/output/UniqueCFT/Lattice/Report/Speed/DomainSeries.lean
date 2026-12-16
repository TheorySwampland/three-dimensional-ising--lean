module

public import UniqueCFT.Lattice.Report.Speed.Series
public import UniqueCFT.Lattice.Report.Speed.DomainCost
public import UniqueCFT.Lattice.Report.Speed.Continuity
import NonzeroQFT.AtlasUpperCubeGeometry

/-! Series identification at every point of the compact input domain.
The linear response formula is valid also at a limiting fixed point,
where there need not be a physical finite-width instrument. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.Step

open Filter QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n s : ℕ} {w : Weight} {a : P.menu.A} (D : Step P n w a)
    {u : Space P.menu.A} (hu : u ∈ D.inputs)
    (hn : 32 ≤ n) (hw : w.value^8*(3/4)<1)
    (x : Site → P.menu.A) (h : Space P.menu.A)

include hu in
theorem domain_micro_limit (i : Site) :
    Tendsto (fun j => D.microGap j x u h i) atTop (𝓝 (D.fineTerm u x h i)) := by
  have hf := source_boxBound w a h i (n := latticeRadius i)
    (mem_box_iff_latticeRadius_le.mpr le_rfl)
  exact (D.expect_limit x hu hf).sub (D.expect_limit (changed a x) hu hf)

include hu in
theorem domain_coarse_limit (k : Site) :
    Tendsto (fun j => D.coarseGap j x u h k) atTop (𝓝 (D.ruleTerm u x h k)) := by
  have : Nonempty P.menu.A := ⟨a⟩
  obtain ⟨_,hf⟩ := (D.response_reads x u h k).boxBound w
  obtain ⟨_,hg⟩ := (D.response_reads (changed a x) u h k).boxBound w
  exact (D.expect_limit x hu hf).sub (D.expect_limit (changed a x) hu hg)

private theorem rate_lt_one {q : ℝ} (hq : 0 < q) (h : w.value^8*q < 1) :
    q < 1 := (le_mul_of_one_le_left hq.le (one_le_pow₀ w.lo.le)).trans_lt h

include hu hn hw in
theorem domain_fine_sum :
    Summable (D.fineTerm u x h) ∧
      Tendsto (fun j : ℕ => ∑ i ∈ input n (8*j), D.microGap (8*j) x u h i)
        atTop (𝓝 (∑' i, D.fineTerm u x h i)) := by
  obtain ⟨B,hB,hb,_⟩ := D.bound_uniform h
  obtain ⟨q,hq,hq',he⟩ := bill_uniform P w D.positive hw B hB.le
  have hJ : Monotone (fun j => input n (8*j)) := fun _ _ hj =>
    box_sub (Nat.mul_le_mul_left n (Nat.add_le_add_right (Nat.mul_le_mul_left 8 hj) 2))
  refine TableVariation.finite (g := fun j => D.microGap (8*j) x u h)
    (fun j => input n (8*j)) hJ ?_ (fun i => (D.domain_micro_limit hu x h i).comp large_radius)
      hq.le (rate_lt_one hq hq') ?_
  · intro i
    filter_upwards [large_radius.eventually_ge_atTop (latticeRadius i)] with j hj
    exact mem_box_iff_latticeRadius_le.mpr
      ((hj.trans (Nat.le_add_right _ 2)).trans (Nat.le_mul_of_pos_left _ D.positive))
  filter_upwards [he,eventually_ge_atTop 1] with j he' hj i
  exact (D.domain_micro_change hu hn hj (by omega : 8*j ≤ 8*(j+1)) hB hb x i).trans he'

include hu hw in
theorem domain_rule_sum :
    Summable (D.ruleTerm u x h) ∧
      Tendsto (fun j : ℕ => ∑ i ∈ box (8*j), D.coarseGap (8*j) x u h i)
        atTop (𝓝 (∑' i, D.ruleTerm u x h i)) := by
  obtain ⟨B,hB,_,hc⟩ := D.bound_uniform h
  obtain ⟨q,hq,hq',he⟩ := bill_uniform P w D.positive hw B hB.le
  have hJ : Monotone (fun j : ℕ => box (8*j)) := fun _ _ hj =>
    box_sub (Nat.mul_le_mul_left 8 hj)
  refine TableVariation.finite (g := fun j => D.coarseGap (8*j) x u h)
    (fun j => box (8*j)) hJ ?_ (fun i => (D.domain_coarse_limit hu x h i).comp large_radius)
      hq.le (rate_lt_one hq hq') ?_
  · intro i
    filter_upwards [large_radius.eventually_ge_atTop (latticeRadius i)] with j hj
    exact mem_box_iff_latticeRadius_le.mpr hj
  filter_upwards [he,eventually_ge_atTop 1] with j he' hj i
  exact (D.domain_coarse_change hu hj (by omega : 8*j ≤ 8*(j+1)) hB hc x i).trans he'

include hu hn hw in
theorem domain_series :
    Tendsto (fun j : ℕ => fderiv ℝ (D.trial (8*j) x) u h) atTop
      (𝓝 ((∑' i, D.fineTerm u x h i) + ∑' i, D.ruleTerm u x h i)) := by
  refine ((D.domain_fine_sum hu hn hw x h).2.add (D.domain_rule_sum hu hw x h).2).congr
    fun j => ?_
  exact (D.derivative (8*j) x _ h).symm

end UniqueCFT.Report.Radial.Step
end
