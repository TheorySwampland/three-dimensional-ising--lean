module

public import UniqueCFT.Lattice.Report.Null.Polynomial
public import UniqueCFT.Lattice.Report.Projection.Posterior
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Bounded local variables have uniformly bounded posteriors. Passing
the two-window screening inequality directly to the limit avoids any
dependence on a lower bound for a whole table word. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Projection

open QFTModel.Ising3D QFTInfra.Foundation MeasureTheory Filter Coupling Lift
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {μ : FieldLaw} {V : Set (Point 2)} {K : Kernel P.menu.A} {R B : ℝ}
    {m k : ℕ} {x y : Site → P.menu.A} {u : Lp ℝ 2 μ.toMeasure}
    (hL : Local K R) (h : Realized P μ K)
    (hv : ∀ z ∈ V, ‖z‖ ≤ (k:ℝ))
    (hu : u ∈ lpMeas ℝ ℝ (localField V) 2 μ.toMeasure)
    (hb : ∀ᵐ X ∂μ.toMeasure, |u X| ≤ B)

include hL hb in
theorem mean_bound (T : Finset Site) (x : Site → P.menu.A) :
    |mean μ K T x u| ≤ B := by
  have hm := mass_pos hL μ T x
  have hi := bounded_record hL μ T x
  rw [mean,abs_div,abs_of_pos hm,div_le_iff₀ hm,mass,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae
    (hi.mul_integrable ((Lp.memLp u).integrable (by norm_num))).abs
    ((hi.integrable le_rfl).const_mul _) ?_)
  filter_upwards [hb] with X hX
  rw [abs_mul,abs_of_pos (positive K T x X)]
  exact mul_le_mul_of_nonneg_right hX (positive K T x X).le

include hL h hv hu hb

theorem bounded_box {l j : ℕ} (hl : m ≤ l) (hj : m ≤ j)
    (hxy : ∀ i ∈ box m, x i = y i) :
    |mean μ K (box l) x u - mean μ K (box j) y u| ≤
      B * Reach.budget (k+1) (box m) (box m) := by
  have hB : 0 ≤ B := hb.exists.elim fun _ he => (abs_nonneg _).trans he
  rw [mean_eq hL _ _ hu,mean_eq hL _ _ hu,← inner_sub_left]
  rcases hB.eq_or_lt with hz|hp
  · have he : u = 0 := by
      apply Lp.ext
      filter_upwards [hb,Lp.coeFn_zero ℝ 2 μ.toMeasure] with X hX h₀
      rw [h₀,Pi.zero_apply]
      exact abs_nonpos_iff.mp (hX.trans hz.ge)
    rw [he,inner_zero_right,abs_zero,← hz,zero_mul]
  exact bounded_tail hL h hv hp hu hb
    (fun _ hi => mem_box_iff_latticeRadius_le.mpr ((mem_box_iff_latticeRadius_le.mp hi).trans hl))
    (fun _ hi => mem_box_iff_latticeRadius_le.mpr ((mem_box_iff_latticeRadius_le.mp hi).trans hj)) hxy

theorem bounded_limit (x : Site → P.menu.A) :
    Tendsto (fun j => mean μ K (box j) x u) atTop (𝓝 (posterior μ K u x)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff.mpr fun ε he => ?_
  have ht := (Reach.budget_limit (k+1)).const_mul B
  rw [mul_zero] at ht
  obtain ⟨m,hm⟩ := (ht.eventually_lt_const he).exists
  refine ⟨m,fun l hl j hj => ?_⟩
  rw [Real.dist_eq]
  exact (bounded_box hL h hv hu hb hl hj (fun _ _ => rfl)).trans_lt hm

theorem posterior_bound (x : Site → P.menu.A) :
    |posterior μ K u x| ≤ B :=
  le_of_tendsto (bounded_limit hL h hv hu hb x).abs
    (.of_forall fun _ => mean_bound hL hb _ x)

theorem posterior_screen (hxy : ∀ i ∈ box m, x i = y i) :
    |posterior μ K u x - posterior μ K u y| ≤
      B * min 2 (Reach.budget (k+1) (box m) (box m)) := by
  have hB : 0 ≤ B := hb.exists.elim fun _ he => (abs_nonneg _).trans he
  rw [mul_min_of_nonneg _ _ hB]
  refine le_min ?_ ?_
  · rw [mul_two]
    exact (abs_sub _ _).trans (add_le_add (posterior_bound hL h hv hu hb x)
      (posterior_bound hL h hv hu hb y))
  · exact le_of_tendsto (((bounded_limit hL h hv hu hb x).sub
      (bounded_limit hL h hv hu hb y)).abs)
      ((eventually_ge_atTop m).mono fun _ hj => bounded_box hL h hv hu hb hj hj hxy)

end UniqueCFT.Report.Projection
end
