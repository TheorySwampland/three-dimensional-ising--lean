module

public import UniqueCFT.Analysis.Modular.Inclusion.Edge
public import UniqueCFT.Analysis.Modular.Inclusion.Uniform

/-! The entire regularizations converge on the closed modular strip
for any vector in the Tomita graph domain. The upper edge is controlled
by the other graph component and its polar conjugate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Logarithm

open Complex Borchers UniqueCFT.Modular.Inclusion Filter
open scoped Real Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {S : StandardSubspace E} {x y : E}

/-- Strong continuation of modular time to the strip of height π. -/
def power (S : StandardSubspace E) (x : E) (z : ℂ) : E :=
  extension (fun n w => smooth S n w x) z

private theorem low_graph (h : Graph S x y) (n : ℕ) :
    Graph S (low S n x) (low S n y) :=
  h.map_of_invariant _ fun _ h₀ => cfc_mem_of_reflect S (middle_continuous n)
    (fun _ => by rw [middle, middle, sub_sub_cancel, add_comm]) h₀

theorem smooth_top (h : Graph S x y) (n : ℕ) (t : ℝ) :
    smooth S n (t + π * I) x = polar S (motion S t (low S n y)) := by
  have hg := smooth_graph S n t x
  rw [smooth_real] at hg
  rw [← hg.unique ((low_graph h n).motion t), polar_twice]

theorem smooth_le (h : Graph S x y) (n : ℕ) {z : ℂ} (hz : z ∈ strip) :
    ‖smooth S n z x‖ ≤ max ‖x‖ ‖y‖ := by
  apply strip_bound ((smooth_differentiable S n).clm_apply (differentiable_const x)) _ _ _ hz
  · obtain ⟨C,_,hc⟩ := smooth_bound S n
    exact ⟨C*‖x‖, fun w hw => (smooth S n w).le_of_opNorm_le (hc w hw) _⟩
  · intro t
    rw [smooth_real, (motion S _).norm_map]
    exact (low_contract S n x).trans (le_max_left _ _)
  · intro t
    rw [smooth_top h, (polar S).norm_map, (motion S _).norm_map]
    exact (low_contract S n y).trans (le_max_right _ _)

private theorem cauchy (h : Graph S x y) :
    UniformCauchySeqOn (fun n z => damp z • smooth S n z x) atTop strip := by
  refine damped_cauchy (f := fun n z => smooth S n z x)
    (u := fun t => motion S t x) (v := fun t => polar S (motion S t y))
    (fun n => (smooth_differentiable S n).clm_apply (differentiable_const x))
    (fun n _ hz => smooth_le h n hz) ?_ ?_
  · apply Metric.tendstoLocallyUniformly_iff.mpr
    intro ε hε t
    refine ⟨Set.univ, Filter.univ_mem, ?_⟩
    filter_upwards [Metric.tendsto_nhds.mp (low_tendsto S x) ε hε] with n hn
    intro s _
    rw [smooth_real, (motion S s).isometry.dist_eq, dist_comm]
    exact hn
  · apply Metric.tendstoLocallyUniformly_iff.mpr
    intro ε hε t
    refine ⟨Set.univ, Filter.univ_mem, ?_⟩
    filter_upwards [Metric.tendsto_nhds.mp (low_tendsto S y) ε hε] with n hn
    intro s _
    rw [smooth_top h, (polar S).isometry.dist_eq, (motion S s).isometry.dist_eq, dist_comm]
    exact hn

theorem power_tendsto (h : Graph S x y) {z : ℂ} (hz : z ∈ strip) :
    Tendsto (fun n => smooth S n z x) atTop (𝓝 (power S x z)) :=
  (strip_limit (cauchy h)).1 z hz

theorem power_analytic (h : Graph S x y) :
    DifferentiableOn ℂ (power S x) Borchers.interior ∧ ContinuousOn (power S x) strip :=
  strip_analytic (f := fun n z => smooth S n z x)
    (fun n => (smooth_differentiable S n).clm_apply (differentiable_const x)) (cauchy h)

theorem power_le (h : Graph S x y) {z : ℂ} (hz : z ∈ strip) :
    ‖power S x z‖ ≤ max ‖x‖ ‖y‖ :=
  le_of_tendsto' (power_tendsto h hz).norm (fun n => smooth_le h n hz)

theorem power_real (h : Graph S x y) (t : ℝ) : power S x t = motion S t x :=
  tendsto_nhds_unique (power_tendsto h (base_point t))
    (((motion S t).continuous.continuousAt.tendsto.comp (low_tendsto S x)).congr fun n =>
      (smooth_real S n t x).symm)

theorem power_top (h : Graph S x y) (t : ℝ) :
    power S x (t + π * I) = polar S (motion S t y) :=
  tendsto_nhds_unique (power_tendsto h (top_point t))
    ((((polar S).continuous.comp (motion S t).continuous).continuousAt.tendsto.comp
      (low_tendsto S y)).congr fun n => (smooth_top h n t).symm)

end UniqueCFT.Modular.Logarithm
end
