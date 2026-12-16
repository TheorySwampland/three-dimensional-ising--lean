module

public import UniqueCFT.Analysis.TableVariation
public import UniqueCFT.Lattice.Report.Speed.Absolute
import NonzeroQFT.AtlasUpperCubeGeometry

/-! Absolute convergence of the two series of site insertions. The
uniform bound on variation of the radius allows passing the limit
through every sum, including newly introduced boundary cells. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.Step

open Filter QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open scoped Classical Topology

theorem large_radius : Tendsto (fun j : ℕ => 8*j) atTop atTop :=
  tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_left j (by decide : 0 < 8)) tendsto_id

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n s : ℕ} {w : Weight} {a : P.menu.A}
    {D : Step P n w a} {W : Allowed P s} {Y : Allowed P (s*n)}

namespace Realized

variable (hy : D.Realized W Y) (hn : 32 ≤ n) (hw : w.value^8*(3/4)<1)
    (x : Site → P.menu.A) (h : Space P.menu.A)

private theorem rate_lt_one {q : ℝ} (hq : 0 < q) (h : w.value^8*q < 1) :
    q < 1 := (le_mul_of_one_le_left hq.le (one_le_pow₀ w.lo.le)).trans_lt h

include hy hn hw in
theorem fine_sum :
    Summable (D.fineTerm (W.radial w a) x h) ∧
      Tendsto (fun j : ℕ => ∑ i ∈ input n (8*j), D.microGap (8*j) x (W.radial w a) h i)
        atTop (𝓝 (∑' i, D.fineTerm (W.radial w a) x h i)) := by
  obtain ⟨B,hB,hb,_⟩ := D.common_bound _ (W.radial_mem w a) h
  obtain ⟨q,hq,hq',he⟩ := bill_uniform P w D.positive hw B hB.le
  have hJ : Monotone (fun j => input n (8*j)) := fun _ _ hj =>
    box_sub (Nat.mul_le_mul_left n (Nat.add_le_add_right (Nat.mul_le_mul_left 8 hj) 2))
  refine TableVariation.finite (g := fun j => D.microGap (8*j) x (W.radial w a) h)
    (fun j => input n (8*j)) hJ ?_ (fun i => (hy.micro_limit x h i).comp large_radius)
      hq.le (rate_lt_one hq hq') ?_
  · intro i
    filter_upwards [large_radius.eventually_ge_atTop (latticeRadius i)] with j hj
    exact mem_box_iff_latticeRadius_le.mpr
      ((hj.trans (Nat.le_add_right _ 2)).trans (Nat.le_mul_of_pos_left _ D.positive))
  filter_upwards [he,eventually_ge_atTop 1] with j he' hj i
  exact (hy.micro_change hn hj (by omega : 8*j ≤ 8*(j+1)) hB hb x i).trans he'

include hy hw in
theorem rule_sum :
    Summable (D.ruleTerm (W.radial w a) x h) ∧
      Tendsto (fun j : ℕ => ∑ i ∈ box (8*j), D.coarseGap (8*j) x (W.radial w a) h i)
        atTop (𝓝 (∑' i, D.ruleTerm (W.radial w a) x h i)) := by
  obtain ⟨B,hB,_,hc⟩ := D.common_bound _ (W.radial_mem w a) h
  obtain ⟨q,hq,hq',he⟩ := bill_uniform P w D.positive hw B hB.le
  have hJ : Monotone (fun j : ℕ => box (8*j)) := fun _ _ hj =>
    box_sub (Nat.mul_le_mul_left 8 hj)
  refine TableVariation.finite (g := fun j => D.coarseGap (8*j) x (W.radial w a) h)
    (fun j => box (8*j)) hJ ?_ (fun i => (hy.coarse_limit x h i).comp large_radius)
      hq.le (rate_lt_one hq hq') ?_
  · intro i
    filter_upwards [large_radius.eventually_ge_atTop (latticeRadius i)] with j hj
    exact mem_box_iff_latticeRadius_le.mpr hj
  filter_upwards [he,eventually_ge_atTop 1] with j he' hj i
  exact (hy.coarse_change hj (by omega : 8*j ≤ 8*(j+1)) hB hc x i).trans he'

include hy hn hw in
theorem series :
    Tendsto (fun j : ℕ => fderiv ℝ (D.trial (8*j) x) (W.radial w a) h) atTop
      (𝓝 ((∑' i, D.fineTerm (W.radial w a) x h i) +
        ∑' i, D.ruleTerm (W.radial w a) x h i)) := by
  refine ((hy.fine_sum hn hw x h).2.add (hy.rule_sum hw x h).2).congr fun j => ?_
  exact (D.derivative (8*j) x _ h).symm

end Realized
end UniqueCFT.Report.Radial.Step
end
