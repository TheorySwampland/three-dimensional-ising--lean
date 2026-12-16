module

public import UniqueCFT.Conformal.Spectrum.Limit

/-! Differentiating a heat operator applied to a moving vector.
Strong continuity and a contraction bound suffice. No operator-norm
continuity at the origin is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum

open Diamond.Domain Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} (hU : PositiveSpectrum U) {s t u : ℝ}

theorem heat_preserves_energy (hs : 0 ≤ s) {x : E} (hx : x ∈ U.generatorDomain) :
    (groupHeat hU).T s x ∈ U.generatorDomain ∧
      energy U ((groupHeat hU).T s x) = (groupHeat hU).T s (energy U x) := by
  have h : PreservesTime U (continuation hU (vertical s)) :=
    continuation_commute hU (by simpa using hs)
  exact h.preserves_energy hx

theorem tendsto_heat_apply {ι : Type*} {l : Filter ι} {f : ι → ℝ} {g : ι → E} {x : E}
    (hs : 0 ≤ s) (hf : Tendsto f l (𝓝 s)) (hp : ∀ᶠ i in l, 0 ≤ f i)
    (hg : Tendsto g l (𝓝 x)) :
    Tendsto (fun i => (groupHeat hU).T (f i) (g i)) l (𝓝 ((groupHeat hU).T s x)) := by
  have hv : Tendsto (fun i => (groupHeat hU).T (f i) x) l (𝓝 ((groupHeat hU).T s x)) :=
    ((vertical_cont hU x s hs).tendsto).comp (tendsto_nhdsWithin_iff.mpr ⟨hf,hp⟩)
  have hz : Tendsto (fun i => (groupHeat hU).T (f i) (g i - x)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hp.mono fun _ h => (groupHeat hU).contract _ h _) (tendsto_iff_norm_sub_tendsto_zero.mp hg)
  simpa only [map_sub, sub_add_cancel, zero_add] using hz.add hv

theorem heat_path_continuous {G : ℝ → E} (hG : ContinuousOn G (Icc 0 t)) :
    ContinuousOn (fun s => (groupHeat hU).T (t-s) (G s)) (Icc 0 t) := by
  intro s hs
  refine tendsto_heat_apply hU (sub_nonneg.mpr hs.2)
    (tendsto_const_nhds.sub nhdsWithin_le_nhds) ?_ (hG s hs)
  filter_upwards [self_mem_nhdsWithin] with i hi
  exact sub_nonneg.mpr hi.2

theorem heat_path_derivative {G : ℝ → E} {v : E} (hst : s < t)
    (hG : HasDerivAt G v s) (hd : G s ∈ U.generatorDomain) :
    HasDerivAt (fun r => (groupHeat hU).T (t-r) (G r))
      ((groupHeat hU).T (t-s) (v + energy U (G s))) s := by
  have hs := sub_pos.mpr hst
  have h₁ : Tendsto (fun h : ℝ => t - (s + h)) (𝓝[≠] 0) (𝓝 (t-s)) := by
    simpa only [add_zero] using tendsto_const_nhds (x := t) |>.sub
      ((tendsto_const_nhds (x := s)).add
        (show Tendsto (fun h : ℝ => h) (𝓝[≠] 0) (𝓝 0) from nhdsWithin_le_nhds))
  have h₂ := tendsto_heat_apply hU hs.le h₁
    ((h₁.eventually (lt_mem_nhds hs)).mono fun _ h => h.le) hG.tendsto_slope_zero
  have h₃ : HasDerivAt (fun r => (groupHeat hU).T (t-r) (G s))
      ((groupHeat hU).T (t-s) (energy U (G s))) s := by
    simpa only [Function.comp_def, neg_smul, one_smul, neg_neg] using!
      (vertical_derivative hU hd hs).scomp (h := fun r => t-r) s
        ((hasDerivAt_id' s).const_sub t)
  rw [hasDerivAt_iff_tendsto_slope_zero, map_add]
  refine (h₂.add h₃.tendsto_slope_zero).congr' (Eventually.of_forall fun h => ?_)
  rw [map_smul, map_sub, ← smul_add, sub_add_sub_cancel]

end UniqueCFT.GNS.Spectrum
end
