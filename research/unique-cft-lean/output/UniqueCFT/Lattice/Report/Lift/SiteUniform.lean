module

public import UniqueCFT.Lattice.Report.Lift.RemoteScore
public import UniqueCFT.Lattice.Report.Lift.ScoreDecay
public import UniqueCFT.Lattice.Report.Lift.UniformSum
import UniqueCFT.Lattice.Report.ReverseDecay
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Linarith

/-! Uniform passage from a finite derivative to the infinite
sum, using a centered estimate for each fixed summand and a
separate exterior estimate for domination. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Filter Projection
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open scoped Topology Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {i : P.menu.I}
    {μ : FieldLaw} {L : Direction P i} {C : ℝ} {κ : ℝ → Kernel P.menu.A}
    {s : Set ℝ} {mesh : ℕ → ℝ}

theorem ScoreBound.site_uniform (h : ScoreBound L C) (hc : 0 < C)
    (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hk : ∀ z ∈ s, Eligible P i μ (κ z)) (hr : ∀ z ∈ s, Realized P μ (κ z))
    (x : Site → P.menu.A) (j : Site) :
    TendstoUniformlyOn (fun n z => siteValue μ (κ z) L (box n) x j)
      (fun z => localResponse μ (κ z) L (shift j x)) atTop s := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  obtain ⟨m,hm⟩ := (((Reach.budget_limit 2).const_mul C).eventually
    (gt_mem_nhds (show C * 0 < ε by simpa using hε))).exists
  filter_upwards [move_cofinal (-j) m,eventually_ge_atTop (latticeRadius j)] with n hn hj z hz
  rw [dist_comm,Real.dist_eq]
  exact (h.gap hc hμ (hk z hz) (hr z hz) x (shift j x)
    (mem_box_iff_latticeRadius_le.mpr hj) hn (fun _ _ => rfl)).trans_lt hm

theorem ScoreBound.dominated (h : ScoreBound L C) (hc : 0 < C)
    (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hk : ∀ z ∈ s, Eligible P i μ (κ z)) (hr : ∀ z ∈ s, Realized P μ (κ z))
    (x : Site → P.menu.A) (a : P.menu.A) :
    ∃ b : Site → ℝ, Summable b ∧ ∀ n, ∀ z ∈ s, ∀ j ∈ box n,
      |siteValue μ (κ z) L (box n) x j -
        siteValue μ (κ z) L (box n) (Function.update x 0 a) j| ≤ b j := by
  obtain ⟨B,hB,hd⟩ := budget_bound 0
  have hf := P.menu.pos
  have hq := ratio_pos
  let D := 2*C / ratio + C*(12/P.menu.floor)*B
  refine ⟨fun j => D * ratio ^ latticeRadius j,
    (summable_sites ratio_pos.le ratio_lt).mul_left D,fun n z hz j hj => ?_⟩
  by_cases hsmall : latticeRadius j ≤ 1
  · have hs : ratio ≤ ratio ^ latticeRadius j := by
      simpa using pow_le_pow_of_le_one ratio_pos.le ratio_lt.le hsmall
    refine (abs_sub _ _).trans ((add_le_add (h.site_le hc hμ (hk z hz) x hj)
      (h.site_le hc hμ (hk z hz) _ hj)).trans ?_)
    rw [← two_mul]
    exact (div_mul_cancel₀ (2*C) hq.ne').symm.le.trans
      (mul_le_mul (le_add_of_nonneg_right (by positivity)) hs hq.le (by unfold D; positivity))
  let m := latticeRadius j - 2
  have hmn : m ≤ n := (Nat.sub_le _ _).trans (mem_box_iff_latticeRadius_le.mp hj)
  have hs : box m ⊆ box n := fun _ hv => mem_box_iff_latticeRadius_le.mpr
    ((mem_box_iff_latticeRadius_le.mp hv).trans hmn)
  have he : (ratio^(m+1))^2 ≤ ratio^latticeRadius j := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one ratio_pos.le ratio_lt.le (by unfold m; omega)
  refine (h.remote hc hμ (hk z hz) (hr z hz) x a hs hj (by unfold m; omega)).trans ?_
  have hq' : Gauge.flux m ≤ B * ratio^latticeRadius j :=
    (hd m).trans (mul_le_mul_of_nonneg_left he hB)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq' (by positivity :
    0 ≤ 12/P.menu.floor)) hc.le).trans ?_
  simp only [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

theorem ScoreBound.uniform_total (h : ScoreBound L C) (hc : 0 < C)
    (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hk : ∀ z ∈ s, Eligible P i μ (κ z)) (hr : ∀ z ∈ s, Realized P μ (κ z))
    (x : Site → P.menu.A) (a : P.menu.A) :
    TendstoUniformlyOn (fun n z => ∑ j ∈ box n, (siteValue μ (κ z) L (box n) x j -
        siteValue μ (κ z) L (box n) (Function.update x 0 a) j))
      (fun z => total a (localResponse μ (κ z) L) x) atTop s := by
  obtain ⟨b,hb,hf⟩ := h.dominated hc hμ hk hr x a
  exact uniform_box_sum (g := fun z j => Projection.change a (localResponse μ (κ z) L) j x)
    hb hf (fun j => (h.site_uniform hc hμ hk hr x j).sub
      (h.site_uniform hc hμ hk hr (Function.update x 0 a) j))

end UniqueCFT.Report.Lift
end
