module

public import UniqueCFT.Lattice.Report.ReverseSourceBox
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Linarith

/-! The reverse operator converges uniformly on each continuous
observable, even without an exponential rate for its dependence on
remote letters. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D Filter Radial
open ConstructiveQFT.Model.Ising3D.ScalingLimit (eventually_subset_box)
open scoped Topology Classical

theorem finite_reading {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    (a : A) {f : (Site → A) → ℝ} (hf : Continuous f) {ε : ℝ} (he : 0 < ε) :
    ∃ m, ∀ x, |f x - f (cut a m x)| ≤ ε := by
  by_contra! h
  choose x hx using h
  obtain ⟨y,_,k,hk,hy⟩ := isCompact_univ.tendsto_subseq (fun i =>
    show x i ∈ Set.univ from Set.mem_univ _)
  have hz : Tendsto (fun n => cut a (k n) (x (k n))) atTop (𝓝 y) := by
    refine tendsto_pi_nhds.mpr fun j => (tendsto_pi_nhds.mp hy j).congr' ?_
    filter_upwards [hk.tendsto_atTop.eventually (eventually_subset_box {j})] with n hn
    exact (cut_box a (k n) _ (hn (Finset.mem_singleton_self j))).symm
  have hl := (((hf.tendsto y).comp hy).sub ((hf.tendsto y).comp hz)).abs
  rw [sub_self,abs_zero] at hl
  obtain ⟨n,hn⟩ := (hl.eventually_lt_const he).exists
  exact (hx (k n)).not_ge hn.le

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n : ℕ} {W : Allowed P s} {V : Allowed P (s*n)} {hn : 0 < n}
    {t : ℝ} {f : (Site → P.menu.A) → ℝ}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]

private theorem cauchy (h : W.Follows V hn t) (a : P.menu.A) (hf : Continuous f)
    {ε : ℝ} (he : 0 < ε) :
    ∃ j : ℕ, ∀ i ≥ j, ∀ l ≥ j, ∀ x,
      |W.back hn t V.slot a (box i) x f - W.back hn t V.slot a (box l) x f| ≤ ε := by
  obtain ⟨m,hm⟩ := finite_reading a hf (show 0 < ε/4 by positivity)
  have : Nonempty P.menu.A := ⟨a⟩
  obtain ⟨C,hC⟩ := (cut_reads a m f).boxBound Radial.standard
  let g := f ∘ cut a m
  have hg (x) : |f x - g x| ≤ ε/4 := hm x
  have hh : 0 < ε / (C+1) := div_pos he (add_pos_of_nonneg_of_pos hC.nonneg zero_lt_one)
  obtain ⟨j,hj⟩ := h.back_cauchy a hC.normalize hh
  refine ⟨j,fun i hi l hl x => ?_⟩
  have hscale (v : ℕ) : C * W.back hn t V.slot a (box v) x (fun z => g z/C) =
      W.back hn t V.slot a (box v) x g := by
    unfold Allowed.back
    dsimp only
    rw [← Law.mean_const_mul]
    exact congrArg (Law.mean _) (funext fun _ => hC.scale _)
  have hd := mul_le_mul_of_nonneg_left (hj i hi l hl x) hC.nonneg
  change C * |W.back hn t V.slot a (box i) x (fun z => g z/C) -
    W.back hn t V.slot a (box l) x (fun z => g z/C)| ≤ _ at hd
  rw [←abs_of_nonneg hC.nonneg,←abs_mul,abs_of_nonneg hC.nonneg,mul_sub,hscale,hscale] at hd
  have hu := W.back_gap hn t V.slot a (box i) x hg
  have hv := W.back_gap hn t V.slot a (box l) x hg
  have hw : (C+1) * (ε/(C+1)) = ε := mul_div_cancel₀ _ (by have := hC.nonneg; positivity)
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hd,abs_le.mp hu,abs_le.mp hv,hw,hh]

theorem reverse_limit (h : W.Follows V hn t) (a : P.menu.A) (hf : Continuous f)
    (x : Site → P.menu.A) :
    Tendsto (fun m => W.back hn t V.slot a (box m) x f) atTop
      (𝓝 (W.reverse hn t V.slot a f x)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff.mpr fun ε he => ?_
  obtain ⟨j,hj⟩ := cauchy h a hf (half_pos he)
  refine ⟨j, fun i hi l hl => ?_⟩
  rw [Real.dist_eq]
  exact (hj i hi l hl x).trans_lt (half_lt_self he)

theorem reverse_uniform (h : W.Follows V hn t) (a : P.menu.A) (hf : Continuous f) :
    TendstoUniformly (fun m x => W.back hn t V.slot a (box m) x f)
      (W.reverse hn t V.slot a f) atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun ε he => ?_
  obtain ⟨j,hj⟩ := cauchy h a hf (half_pos he)
  filter_upwards [eventually_ge_atTop j] with i hi x
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (le_of_tendsto (((reverse_limit h a hf x).sub tendsto_const_nhds).abs)
    ((eventually_ge_atTop j).mono fun l hl => hj l hl i hi x)) (half_lt_self he)

theorem reverse_continuous (h : W.Follows V hn t) (a : P.menu.A) (hf : Continuous f) :
    Continuous (W.reverse hn t V.slot a f) := by
  have : Nonempty P.menu.A := ⟨a⟩
  exact (reverse_uniform h a hf).continuous (.of_forall fun _ =>
    (W.back_local a hn t V.slot _ _).continuous)

end UniqueCFT.Report.Null
end
