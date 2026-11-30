module

public import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.Linarith

/-! Bounded holomorphic extensions pass to pointwise limits of their traces. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter Metric Set
open scoped Topology

private theorem exists_common_lipschitz_ball {ι : Type*} {U : Set ℂ} (hU : IsOpen U)
    {G : ι → ℂ → ℂ} {B : ℝ} (hB : 0 ≤ B) (hG : ∀ i, DifferentiableOn ℂ (G i) U)
    (hbound : ∀ i z, z ∈ U → ‖G i z‖ ≤ B) {x : ℂ} (hx : x ∈ U) :
    ∃ r > 0, ball x r ⊆ U ∧ ∃ L ≥ 0,
      ∀ i a b, a ∈ ball x r → b ∈ ball x r → dist (G i a) (G i b) ≤ L * dist a b := by
  obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.mp hU x hx
  let r := R / 2
  have hr : 0 < r := div_pos hR (by norm_num)
  have hball : ball x r ⊆ U := (ball_subset_ball (by dsimp [r]; linarith)).trans hsub
  have hclosed {a : ℂ} (ha : a ∈ ball x r) : closedBall a r ⊆ U := by
    refine fun z hz => hsub (mem_ball.mpr ((dist_triangle z a x).trans_lt ?_))
    have haz := mem_closedBall.mp hz
    have hax := mem_ball.mp ha
    dsimp [r] at haz hax
    linarith
  have hderiv (i : ι) (a : ℂ) (ha : a ∈ ball x r) : ‖deriv (G i) a‖ ≤ B / r :=
    Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr ((hG i).diffContOnCl_ball (hclosed ha))
      (fun z hz => hbound i z (hclosed ha (sphere_subset_closedBall hz)))
  refine ⟨r, hr, hball, B / r, div_nonneg hB hr.le, fun i a b ha hb => ?_⟩
  simpa only [dist_eq_norm] using Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (hG i).differentiableAt (hU.mem_nhds (hball hz))) (hderiv i)
    (convex_ball x r) hb ha

private theorem tendstoLocallyUniformlyOn_of_holomorphic_pointwise {ι : Type*}
    {U : Set ℂ} (hU : IsOpen U) {l : Filter ι} [l.NeBot] {G : ι → ℂ → ℂ} {F : ℂ → ℂ}
    {B : ℝ} (hB : 0 ≤ B) (hG : ∀ i, DifferentiableOn ℂ (G i) U)
    (hbound : ∀ i z, z ∈ U → ‖G i z‖ ≤ B)
    (hlim : ∀ z ∈ U, Tendsto (fun i => G i z) l (𝓝 (F z))) :
    TendstoLocallyUniformlyOn G F l U := by
  refine tendstoLocallyUniformlyOn_iff.mpr fun ε hε x hx => ?_
  obtain ⟨r, hr, hsub, L, hL, hGdist⟩ := exists_common_lipschitz_ball hU hB hG hbound hx
  let δ := min r (ε / (3 * (L + 1)))
  have hδ : 0 < δ := lt_min hr (by positivity)
  refine ⟨ball x δ, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hδ), ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (hlim x hx) (ε / 3) (by positivity)] with i hi y hy
  have hy' : y ∈ ball x r := ball_subset_ball (min_le_left _ _) hy
  have hyε : dist y x < ε / (3 * (L + 1)) :=
    (mem_ball.mp hy).trans_le (min_le_right _ _)
  have hsmall : L * dist y x < ε / 3 := by
    have := (lt_div_iff₀ (show 0 < 3 * (L + 1) by positivity)).1 hyε
    nlinarith [dist_nonneg (x := y) (y := x)]
  have hFdist : dist (F y) (F x) ≤ L * dist y x :=
    le_of_tendsto' ((hlim y (hsub hy')).dist (hlim x hx))
      fun j => hGdist j y x hy' (mem_ball_self hr)
  calc
    dist (F y) (G i y) ≤ dist (F y) (F x) + dist (F x) (G i y) := dist_triangle _ _ _
    _ ≤ dist (F y) (F x) + (dist (F x) (G i x) + dist (G i x) (G i y)) :=
      add_le_add le_rfl (dist_triangle _ _ _)
    _ < ε := by
      have h := hGdist i y x hy' (mem_ball_self hr)
      rw [dist_comm (F x), dist_comm (G i x) (G i y)]
      linarith

/-- A uniformly bounded family of holomorphic functions converges to a bounded
holomorphic limit along some ultrafilter refining `l`. -/
theorem exists_holomorphic_ultrafilter_limit_of_norm_le {ι : Type*} {U : Set ℂ}
    (hU : IsOpen U) {l : Filter ι} [l.NeBot] {G : ι → ℂ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hG : ∀ i, DifferentiableOn ℂ (G i) U) (hbound : ∀ i z, z ∈ U → ‖G i z‖ ≤ B) :
    ∃ u : Ultrafilter ι, (u : Filter ι) ≤ l ∧
      ∃ F : ℂ → ℂ, DifferentiableOn ℂ F U ∧ (∀ z ∈ U, ‖F z‖ ≤ B) ∧
        ∀ z ∈ U, Tendsto (fun i => G i z) u (𝓝 (F z)) := by
  classical
  obtain ⟨u, hu⟩ := Ultrafilter.exists_le l
  have hex (z : ℂ) : ∃ w : ℂ, z ∈ U →
      Tendsto (fun i => G i z) u (𝓝 w) ∧ ‖w‖ ≤ B := by
    by_cases hz : z ∈ U
    · have hmem : closedBall (0 : ℂ) B ∈ u.map (fun i => G i z) := by
        rw [Ultrafilter.mem_map, ← Ultrafilter.mem_coe]
        exact Eventually.of_forall fun i => by simpa using hbound i z hz
      obtain ⟨w, hw, hlim⟩ := (isCompact_closedBall (0 : ℂ) B).ultrafilter_le_nhds' _ hmem
      exact ⟨w, fun _ => ⟨hlim, by simpa using hw⟩⟩
    · exact ⟨0, fun h => (hz h).elim⟩
  choose F hF using hex
  have hlim := tendstoLocallyUniformlyOn_of_holomorphic_pointwise hU hB hG hbound
    (fun z hz => (hF z hz).1)
  exact ⟨u, hu, F, hlim.differentiableOn (.of_forall hG) hU,
    fun z hz => (hF z hz).2, fun z hz => (hF z hz).1⟩

/-- At every point where the family already converges along `l`, its holomorphic
limit along a refining ultrafilter takes that limit value. -/
theorem exists_holomorphic_limit_of_norm_le {ι : Type*} {U : Set ℂ} (hU : IsOpen U)
    {l : Filter ι} [l.NeBot] {G : ι → ℂ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hG : ∀ i, DifferentiableOn ℂ (G i) U) (hbound : ∀ i z, z ∈ U → ‖G i z‖ ≤ B) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F U ∧ (∀ z ∈ U, ‖F z‖ ≤ B) ∧
      ∀ z ∈ U, ∀ {w : ℂ}, Tendsto (fun i => G i z) l (𝓝 w) → F z = w := by
  obtain ⟨u, hu, F, hF, hnorm, hlim⟩ :=
    exists_holomorphic_ultrafilter_limit_of_norm_le (l := l) hU hB hG hbound
  exact ⟨F, hF, hnorm, fun z hz _ hw => tendsto_nhds_unique (hlim z hz) (hw.mono_left hu)⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
