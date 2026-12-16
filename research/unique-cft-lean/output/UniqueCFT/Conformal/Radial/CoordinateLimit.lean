module

public import UniqueCFT.Conformal.Radial.Coordinate
import Mathlib.Analysis.Normed.Group.Tannery

/-! The radial coordinate extends canonically to sums of localized
observables with a summable radius weight. Its definition by the large
sphere limit proves independence of the chosen decomposition. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open Filter
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Real (exp exp_pos)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d r R : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    {hs : IsScaleCovariant μ Δ} (hcf : IsConformalField μ Δ)
    {x y : Ambient μ} {u v : Space μ}

def HasCoordinate (hs : IsScaleCovariant μ Δ) (d : ℝ) (x : Ambient μ) (u : Space μ) : Prop :=
  Tendsto (fun R : ℝ => coordinate hs d R x) atTop (𝓝 u)

theorem HasCoordinate.unique (hu : HasCoordinate hs d x u) (hv : HasCoordinate hs d x v) :
    u = v := tendsto_nhds_unique hu hv

theorem HasCoordinate.add (hu : HasCoordinate hs d x u) (hv : HasCoordinate hs d y v) :
    HasCoordinate hs d (x+y) (u+v) := by
  unfold HasCoordinate at *
  simpa only [map_add] using hu.add hv

theorem HasCoordinate.smul (hu : HasCoordinate hs d x u) (c : ℝ) :
    HasCoordinate hs d (c • x) (c • u) := by
  unfold HasCoordinate at *
  simpa only [map_smul] using hu.const_smul c

theorem HasCoordinate.scale (hu : HasCoordinate hs d x u) (t : ℝ) :
    HasCoordinate hs d (move hs t x) (exp (-t*d) • u) := by
  unfold HasCoordinate at *
  have h : Tendsto (fun R : ℝ => coordinate hs d (exp t * R) x) atTop (𝓝 u) :=
    hu.comp (tendsto_id.const_mul_atTop (exp_pos t))
  refine (h.const_smul (exp (-t*d))).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [← coordinate_scale hs d t (mul_pos (exp_pos t) hR) x,Real.exp_neg,
    inv_mul_cancel_left₀ (exp_pos _).ne']

include hμ in
theorem coordinate_local (d : ℝ) (hr : 0 < r) (hx : x ∈ localSpace μ (inside r)) :
    HasCoordinate hcf.1 d x (coordinate hcf.1 d r x) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop r] with R hR
  exact (coordinate_grow hμ hcf d hr hR hx).symm

include hμ in
theorem coordinate_bound (hd : 0 ≤ d) (hR : 0 < R) (hr : 0 < r)
    (hx : x ∈ localSpace μ (inside r)) :
    ‖coordinate hcf.1 d R x‖ ≤ r^d * ‖x‖ := by
  rcases le_total r R with hb|hb
  · rw [coordinate_grow hμ hcf d hr hb hx]
    exact coordinate_le hcf.1 d hr _
  exact (coordinate_le hcf.1 d hR _).trans
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hR.le hb hd) (norm_nonneg _))

include hμ in
theorem coordinate_series {ι : Type*} {f : ι → Ambient μ} {s : ι → ℝ}
    (hd : 0 ≤ d) (hr : ∀ i, 1 ≤ s i) (hf : ∀ i, f i ∈ localSpace μ (inside (s i)))
    (ha : Summable (fun i => s i ^ d * ‖f i‖)) :
    HasCoordinate hcf.1 d (∑' i, f i) (∑' i, coordinate hcf.1 d (s i) (f i)) := by
  have hs' : Summable f := ha.of_norm_bounded fun i =>
    le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_rpow (hr i) hd)
  have hm := tendsto_tsum_of_dominated_convergence
    (f := fun R i => coordinate hcf.1 d R (f i))
    (g := fun i => coordinate hcf.1 d (s i) (f i))
    ha (fun i => coordinate_local hμ hcf d (zero_lt_one.trans_le (hr i)) (hf i)) (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      exact fun i => coordinate_bound hμ hcf hd hR (zero_lt_one.trans_le (hr i)) (hf i))
  exact hm.congr fun R => ((coordinate hcf.1 d R).map_tsum hs').symm

end UniqueCFT.Radial
end
