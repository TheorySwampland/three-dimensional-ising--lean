module

public import UniqueCFT.Lattice.Report.Projection.Variation
import NonzeroQFT.AtlasUpperCubeGeometry

/-! The posterior of a local square-integrable reading is defined
on every full table. Any cofinal family of finite observations gives
the same value. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Projection

open QFTModel.Ising3D QFTInfra.Foundation MeasureTheory Filter Coupling Lift
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)
open scoped Classical Topology RealInnerProductSpace

variable {A : Type} [Fintype A] {K : Kernel A} {μ : FieldLaw} {V : Set (Point 2)}
    {R B : ℝ} {u v : Lp ℝ 2 μ.toMeasure} {S : Finset Site} {m : ℕ}

private theorem cubes (m : ℕ) : ∀ᶠ n : ℕ in atTop, box m ⊆ box n :=
  (eventually_ge_atTop m).mono fun _ hn _ hi =>
    mem_box_iff_latticeRadius_le.mpr ((mem_box_iff_latticeRadius_le.mp hi).trans hn)

theorem error_limit (c : ℝ) :
    Tendsto (fun m : ℕ => c * ratio^(m+1)) atTop (𝓝 0) := by
  simpa only [mul_zero] using ((tendsto_add_atTop_iff_nat 1).mpr
    (tendsto_pow_atTop_nhds_zero_of_lt_one ratio_pos.le ratio_lt)).const_mul c

namespace Uniform

variable (h : Uniform μ K V B) (hu : u ∈ lpMeas ℝ ℝ (localField V) 2 μ.toMeasure)
    (hv : v ∈ lpMeas ℝ ℝ (localField V) 2 μ.toMeasure)

include h hu

theorem limit (x : Site → A) :
    Tendsto (fun n => mean μ K (box n) x u) atTop (𝓝 (posterior μ K u x)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff.mpr fun ε he => ?_
  obtain ⟨m,hm⟩ := ((error_limit (B * ‖u‖)).eventually_lt_const he).exists
  obtain ⟨n,hn⟩ := eventually_atTop.mp (cubes m)
  refine ⟨n,fun k hk l hl => ?_⟩
  rw [Real.dist_eq]
  exact (h.tail u hu m _ _ x x (hn k hk) (hn l hl) (fun _ _ => rfl)).trans_lt hm

theorem gap (hS : box m ⊆ S) {x y : Site → A} (hxy : ∀ i ∈ box m, x i = y i) :
    |mean μ K S x u - posterior μ K u y| ≤ B * ‖u‖ * ratio^(m+1) :=
  le_of_tendsto ((tendsto_const_nhds.sub (h.limit hu y)).abs)
    ((cubes m).mono fun n hn => h.tail u hu m S (box n) x y hS hn hxy)

theorem cofinal {ι : Type*} {l : Filter ι} {O : ι → Finset Site}
    (hO : ∀ m, ∀ᶠ j in l, box m ⊆ O j) (x : Site → A) :
    Tendsto (fun j => mean μ K (O j) x u) l (𝓝 (posterior μ K u x)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨m,hm⟩ := ((error_limit (B * ‖u‖)).eventually_lt_const he).exists
  filter_upwards [hO m] with j hj
  rw [Real.dist_eq]
  exact (h.gap hu hj (fun _ _ => rfl)).trans_lt hm

theorem decay : Decay ratio (B * ‖u‖) (posterior μ K u) := by
  refine ⟨ratio_pos,ratio_lt,mul_nonneg h.nonneg (norm_nonneg _),fun x => ?_,?_⟩
  · exact le_of_tendsto (h.limit hu x).abs (.of_forall fun n => h.bound u hu (box n) x)
  intro m x y hxy
  exact le_of_tendsto (((h.limit hu x).sub (h.limit hu y)).abs)
    ((cubes m).mono fun n hn => h.tail u hu m (box n) (box n) x y hn hn hxy)

include hv in
theorem add (hL : Local K R) :
    posterior μ K (u+v) = posterior μ K u + posterior μ K v := by
  ext x
  have huv := (lpMeas ℝ ℝ (localField V) 2 μ.toMeasure).add_mem hu hv
  refine tendsto_nhds_unique (h.limit huv x)
    (((h.limit hu x).add (h.limit hv x)).congr fun n => ?_)
  simp only [mean_eq hL _ _ huv,mean_eq hL _ _ hu,mean_eq hL _ _ hv,inner_add_right]

theorem smul (hL : Local K R) (c : ℝ) :
    posterior μ K (c • u) = c • posterior μ K u := by
  ext x
  have hcu := (lpMeas ℝ ℝ (localField V) 2 μ.toMeasure).smul_mem c hu
  refine tendsto_nhds_unique (h.limit hcu x)
    (((h.limit hu x).const_mul c).congr fun n => ?_)
  simp only [mean_eq hL _ _ hcu,mean_eq hL _ _ hu,real_inner_smul_right]

end Uniform
end UniqueCFT.Report.Projection
end
