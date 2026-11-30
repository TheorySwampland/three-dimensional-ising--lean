module

public import NonzeroQFT.OSAnalysis
public import NonzeroQFT.OSCutoffProduct
public import NonzeroQFT.OSSymmetry
import Mathlib.Topology.MetricSpace.Equicontinuity

/-! Convergence of equicontinuous joint distributions from convergence on tensor tests. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom Filter MeasureTheory
open scoped Topology

/-- An equicontinuous sequence of linear functionals converges pointwise to a continuous
linear functional if it converges on the generators of a dense linear subspace. -/
theorem exists_clm_limit_of_equicontinuous_of_dense_span
    {E : Type*} [AddCommMonoid E] [Module ℂ E] [TopologicalSpace E]
    (N : ℕ → E →ₗ[ℂ] ℂ) (heq : Equicontinuous fun j x => N j x)
    {s : Set E} (hdense : Dense (Submodule.span ℂ s : Set E))
    (hconv : ∀ x ∈ s, ∃ z : ℂ, Tendsto (fun j => N j x) atTop (𝓝 z)) :
    ∃ M : E →L[ℂ] ℂ, ∀ x, Tendsto (fun j => N j x) atTop (𝓝 (M x)) := by
  have hspan (x : E) (hx : x ∈ Submodule.span ℂ s) :
      ∃ z : ℂ, Tendsto (fun j => N j x) atTop (𝓝 z) := by
    induction hx using Submodule.span_induction with
    | mem x hx => exact hconv x hx
    | zero => exact ⟨0, by simpa only [map_zero] using tendsto_const_nhds⟩
    | add x y _ _ hx hy =>
      obtain ⟨zx, hx⟩ := hx
      obtain ⟨zy, hy⟩ := hy
      exact ⟨zx + zy, by simpa only [map_add] using hx.add hy⟩
    | smul c x _ hx =>
      obtain ⟨z, hz⟩ := hx
      exact ⟨c • z, by simpa only [map_smul] using hz.const_smul c⟩
  have hCauchy (x : E) : CauchySeq (fun j => N j x) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    have hthird : 0 < ε / 3 := by positivity
    obtain ⟨y, hy, hxy⟩ := hdense.inter_nhds_nonempty
      ((Metric.equicontinuousAt_iff_right.mp (heq x)) (ε / 3) hthird)
    obtain ⟨z, hz⟩ := hspan y hy
    obtain ⟨J, hJ⟩ := Metric.cauchySeq_iff.mp hz.cauchySeq (ε / 3) hthird
    refine ⟨J, fun j hj k hk => ?_⟩
    change ∀ i, dist (N i x) (N i y) < ε / 3 at hxy
    calc
      dist (N j x) (N k x) ≤ dist (N j x) (N j y) +
          (dist (N j y) (N k y) + dist (N k y) (N k x)) :=
        (dist_triangle (N j x) (N j y) (N k x)).trans
          (add_le_add le_rfl (dist_triangle (N j y) (N k y) (N k x)))
      _ < ε := by
        rw [dist_comm (N k y) (N k x)]
        linarith [hxy j, hJ j hj k hk, hxy k]
  let L (x : E) := limUnder atTop (fun j => N j x)
  have hL (x : E) : Tendsto (fun j => N j x) atTop (𝓝 (L x)) :=
    (hCauchy x).tendsto_limUnder
  refine ⟨{ toLinearMap := { toFun := L, map_add' := ?_, map_smul' := ?_ }
            cont := (tendsto_pi_nhds.mpr hL).continuous_of_equicontinuous heq }, hL⟩
  · intro x y
    exact tendsto_nhds_unique (hL (x + y)) (by simpa only [map_add] using (hL x).add (hL y))
  · intro c x
    change L (c • x) = c • L x
    exact tendsto_nhds_unique (hL (c • x)) (by simpa only [map_smul] using (hL x).const_smul c)

/-- The limiting joint Schwartz distribution is determined by convergence on real external
products under a common equicontinuity estimate. -/
theorem exists_joint_limit_of_equicontinuous {n : ℕ} (hdense : SchwartzTensorDensity)
    (N : ℕ → Test 2 n →L[ℂ] ℂ) (heq : Equicontinuous fun j t => N j t)
    (hconv : ∀ (f : Fin n → RealTest) (t : Test 2 n), IsRealTensor f t →
      ∃ z : ℂ, Tendsto (fun j => N j t) atTop (𝓝 z)) :
    ∃ M : Test 2 n →L[ℂ] ℂ, ∀ t, Tendsto (fun j => N j t) atTop (𝓝 (M t)) :=
  exists_clm_limit_of_equicontinuous_of_dense_span
    (fun j => (N j).toLinearMap) heq (hdense n) fun t ⟨f, ht⟩ => hconv f t ht

/-- A common continuous bound that vanishes at zero gives equicontinuity of linear functionals. -/
theorem equicontinuous_of_continuous_norm_bound
    {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    (N : ℕ → E →ₗ[ℂ] ℂ) {b : E → ℝ} (hb : Continuous b) (hb0 : b 0 = 0)
    (hbound : ∀ j x, ‖N j x‖ ≤ b x) : Equicontinuous fun j x => N j x := by
  intro x
  have hbx : Continuous fun y : E => b (x - y) :=
    hb.comp (continuous_const.sub continuous_id)
  have hlim : Tendsto (fun y => b (x - y)) (𝓝 x) (𝓝 0) := by
    simpa only [sub_self, hb0] using hbx.tendsto x
  apply Metric.equicontinuousAt_of_continuity_modulus _ hlim
  exact Eventually.of_forall fun y j => by
    simpa only [dist_eq_norm, map_sub] using hbound j (x - y)

/-- One ultrafilter gives simultaneous pointwise limits of linear functionals with a common
continuous bound. Closed complex balls give the limits and preserve the bound. -/
theorem exists_clm_ultrafilter_limit_of_continuous_norm_bound
    {I E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    (u : Ultrafilter I) (N : I → E →ₗ[ℂ] ℂ) {b : E → ℝ} (hb : Continuous b) (hb0 : b 0 = 0)
    (hbound : ∀ᶠ j in (u : Filter I), ∀ x, ‖N j x‖ ≤ b x) :
    ∃ M : E →L[ℂ] ℂ, ∀ x, Tendsto (fun j => N j x) (u : Filter I) (𝓝 (M x)) ∧ ‖M x‖ ≤ b x := by
  have hex (x : E) : ∃ z : ℂ, Tendsto (fun j => N j x) (u : Filter I) (𝓝 z) ∧ ‖z‖ ≤ b x := by
    have hmem : Metric.closedBall (0 : ℂ) (b x) ∈ u.map (fun j => N j x) := by
      rw [Ultrafilter.mem_map, ← Ultrafilter.mem_coe]
      exact hbound.mono fun j hj => by simpa using hj x
    obtain ⟨z, hz, hlim⟩ := (isCompact_closedBall (0 : ℂ) (b x)).ultrafilter_le_nhds' _ hmem
    exact ⟨z, hlim, by simpa using hz⟩
  choose L hL using hex
  let Lₗ : E →ₗ[ℂ] ℂ := {
    toFun := L
    map_add' := fun x y => tendsto_nhds_unique (hL (x + y)).1
      (by simpa only [map_add] using (hL x).1.add (hL y).1)
    map_smul' := by
      intro c x
      change L (c • x) = c • L x
      exact tendsto_nhds_unique (hL (c • x)).1
        (by simpa only [map_smul] using (hL x).1.const_smul c) }
  have hb_lim : Tendsto b (𝓝 (0 : E)) (𝓝 0) := hb0 ▸ hb.tendsto 0
  have hcont : Continuous Lₗ := continuous_of_tendsto_nhds_zero Lₗ
    (squeeze_zero_norm (fun x => (hL x).2) hb_lim)
  exact ⟨⟨Lₗ, hcont⟩, hL⟩

/-- Convergence of mixed field moments gives convergence on every joint Schwartz test if
the lattice functionals are linear and equicontinuous and real tensor density holds. -/
theorem exists_cutoffJointConvergence_of_equicontinuous
    {ν : ProbabilityMeasure SpinConfiguration} {p : NormalizationProbe}
    {a : ℕ → ℝ} {μ : FieldLaw} (hdense : SchwartzTensorDensity)
    (hlinear : ∀ n j : ℕ, IsLinearMap ℂ (cutoffJointMoment ν p (a j) n))
    (heq : ∀ n : ℕ, Equicontinuous fun j => cutoffJointMoment ν p (a j) n)
    (hmag : ∀ᶠ j in atTop, IsMagnetizationAtMesh (a j))
    (hm : ProbeMomentsConverge ν p a μ) : ∃ M : MomentDistribution, CutoffJointConvergence ν p a M := by
  have hex (n : ℕ) : ∃ L : Test 2 n →L[ℂ] ℂ, ∀ t,
      Tendsto (fun j => cutoffJointMoment ν p (a j) n t) atTop (𝓝 (L t)) := by
    apply exists_clm_limit_of_equicontinuous_of_dense_span
      (fun j => IsLinearMap.mk' _ (hlinear n j)) (heq n) (hdense n)
    rintro t ⟨f, ht⟩
    refine ⟨mixedMoment μ f, ?_⟩
    apply ((Complex.continuous_ofReal.tendsto _).comp (hm n f).2.2).congr'
    filter_upwards [hmag] with j hj
    exact (cutoffJointMoment_eq_mixedMoment ν p hj f t ht).symm
  choose M hM using hex
  exact ⟨M, hM⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
