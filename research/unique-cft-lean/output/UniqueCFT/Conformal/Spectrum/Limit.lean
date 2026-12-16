module

public import UniqueCFT.Conformal.Spectrum.Ground

/-! Long imaginary times project strongly onto the vacuum. The proof
uses midpoint reflection, contractivity, and closedness of the generator
with the holomorphic smoothing estimate. No spectral gap is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum

open Diamond.Domain Filter
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} (hU : PositiveSpectrum U) {s t : ℝ}

theorem heat_inner (hs : 0 ≤ s) (x y : E) :
    ⟪(groupHeat hU).T s x,y⟫_ℂ = ⟪x,(groupHeat hU).T s y⟫_ℂ := by
  change ⟪continuation hU (vertical s) x,y⟫_ℂ = ⟪x,continuation hU (vertical s) y⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_right, vertical_selfAdjoint hU hs]

theorem heat_midpoint (hs : 0 ≤ s) (ht : 0 ≤ t) (x : E) :
    ⟪(groupHeat hU).T s x,(groupHeat hU).T t x⟫_ℂ =
      ⟪(groupHeat hU).T ((s+t)/2) x,(groupHeat hU).T ((s+t)/2) x⟫_ℂ := by
  have hm : 0 ≤ (s+t)/2 := by positivity
  rw [heat_inner hU hs, heat_inner hU hm, ← (groupHeat hU).add _ _ hs ht,
    ← (groupHeat hU).add _ _ hm hm, add_halves]

theorem heat_antitone (hs : 0 ≤ s) (hst : s ≤ t) (x : E) :
    ‖(groupHeat hU).T t x‖^2 ≤ ‖(groupHeat hU).T s x‖^2 := by
  rw [← sub_add_cancel t s, (groupHeat hU).add _ _ (sub_nonneg.mpr hst) hs]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((groupHeat hU).contract _ (sub_nonneg.mpr hst) _) _

theorem heat_dist_sq (hs : 0 ≤ s) (hst : s ≤ t) (x : E) :
    dist ((groupHeat hU).T s x) ((groupHeat hU).T t x) ^ 2 ≤
      ‖(groupHeat hU).T s x‖^2 - ‖(groupHeat hU).T t x‖^2 := by
  rw [dist_eq_norm, norm_sub_sq (𝕜 := ℂ), heat_midpoint hU hs (hs.trans hst),
    inner_self_eq_norm_sq]
  linarith [heat_antitone hU (s := (s+t)/2) (t := t) (by linarith) (by linarith) x]

theorem heat_cauchy (x : E) :
    Cauchy (map (fun t => (groupHeat hU).T t x) atTop) := by
  let F (t : ℝ) := (groupHeat hU).T t x
  let f (t : ℝ) := ‖F (max t 0)‖^2
  have hm : Antitone f := fun _ _ h => heat_antitone hU (le_max_right _ _)
    (max_le_max h le_rfl) x
  have hb : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨t,rfl⟩; exact sq_nonneg _⟩
  have hl := tendsto_atTop_ciInf hm hb
  refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
  let S := {s : ℝ | 0 ≤ s ∧ f s < (⨅ i, f i) + ε^2}
  have hS : S ∈ atTop := (eventually_ge_atTop 0).and
    (hl.eventually (gt_mem_nhds (lt_add_of_pos_right _ (by positivity))))
  have hd {s t : ℝ} (hs : s ∈ S) (hst : s ≤ t) : dist (F s) (F t) < ε := by
    have h : f s - f t < ε^2 := by linarith [hs.2, ciInf_le hb t]
    unfold f at h
    rw [max_eq_left hs.1, max_eq_left (hs.1.trans hst)] at h
    have h' : dist (F s) (F t)^2 < ε^2 := (heat_dist_sq hU hs.1 hst x).trans_lt h
    nlinarith
  refine ⟨F '' S, mem_map.mpr (mem_of_superset hS (Set.subset_preimage_image _ _)), ?_⟩
  rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩
  rcases le_total s t with h | h
  · exact hd hs h
  · rw [dist_comm]; exact hd ht h

theorem heat_energy_tendsto_zero (x : E) :
    Tendsto (fun t => energy U ((groupHeat hU).T t x)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    _ ((tendsto_const_nhds (x := ‖x‖)).div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact heat_energy_bound hU ht x

theorem heat_ground_limit (x : E) :
    ∃ y, Tendsto (fun t => (groupHeat hU).T t x) atTop (𝓝 y) ∧
      y ∈ U.generatorDomain ∧ energy U y = 0 := by
  obtain ⟨y,hy⟩ := cauchy_iff_exists_le_nhds.mp (heat_cauchy hU x)
  refine ⟨y,hy,closed_energy U ?_ hy (heat_energy_tendsto_zero hU x)⟩
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact (smooth_heat hU ht x).mem

variable (R : WightmanFamily 2)

theorem timeHeat_limit (x : space R) :
    Tendsto (fun t => (timeHeat R).T t x) atTop (𝓝 (vacuumPart R x)) := by
  let hU := positiveSpectrum R Diamond.time time_future
  obtain ⟨y,hy,hd,h0⟩ := heat_ground_limit hU x
  have h : ⟪vacuum R,y⟫_ℂ = ⟪vacuum R,x⟫_ℂ := by
    apply tendsto_nhds_unique ((tendsto_const_nhds (x := vacuum R)).inner hy)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [← heat_inner hU ht]
    exact congrArg (fun v => ⟪v,x⟫_ℂ) (heat_vacuum R Diamond.time time_future ht).symm
  have he : y = vacuumPart R x := (unique_ground R hd h0).trans
    (congrArg (fun c : ℂ => c • vacuum R) h)
  rw [← he]
  exact hy

end UniqueCFT.GNS.Spectrum
end
