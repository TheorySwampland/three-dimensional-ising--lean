module

public import UniqueCFT.Analysis.Modular.Bisognano.SchwartzContinuous
public import UniqueCFT.Analysis.Modular.Bisognano.Slope
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Algebra.IsUniformGroup.Basic

/-!
# Applying a tempered distribution to a holomorphic family

On any disk in the interior, the difference quotients are Cauchy
in each Schwartz seminorm by two applications of the Schwarz lemma.
Only the target of the continuous linear map has to be complete.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Bisognano.RapidFamily

open Filter Set Metric
open scoped Topology SchwartzMap

variable {m : ℕ} {F : ℂ → Flat m → ℂ} {S : Set ℂ} (h : RapidFamily F S)
    {R : ℝ} {z : ℂ}

theorem slope_bound (hr : 0 < R) (hb : closedBall z R ⊆ S) (k n : ℕ) :
    ∃ K : ℝ, ∀ w ∈ ball z R, ∀ u ∈ ball z R, w ≠ z → u ≠ z →
      SchwartzMap.seminorm ℂ k n (slope h.test z w - slope h.test z u) ≤
        K * (dist w z + dist u z) := by
  obtain ⟨C, hC⟩ := h.bound _ (isCompact_closedBall z R) hb k n
  refine ⟨2 * (2*|C| / R) / R, fun w hw u hu hw' hu' => ?_⟩
  refine SchwartzMap.seminorm_le_bound ℂ k n _ (by positivity) ?_
  intro p
  let g (a : ℂ) := (‖p‖^k : ℝ) • iteratedFDeriv ℝ n (F a) p
  have hg : Differentiable ℂ g := (h.hol n p).const_smul (‖p‖^k : ℝ)
  have hgb (a : ℂ) (ha : a ∈ ball z R) : ‖g a‖ ≤ |C| := by
    unfold g
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (hC a (ball_subset_closedBall ha) p).trans (le_abs_self _)
  have hv (a : ℂ) (ha : a ∈ ball z R) :
      weighted k n p (slope h.test z a) = slope g z a := by
    rw [slope_def_module, map_smul, map_sub, h.weighted_eq (hb (ball_subset_closedBall ha)),
      h.weighted_eq (hb (mem_closedBall_self hr.le)), slope_def_module]
  rw [← norm_weighted, map_sub, hv w hw, hv u hu]
  exact slope_distance hr hg.differentiableOn hgb hw hu hw' hu'

theorem slopes (hr : 0 < R) (hb : closedBall z R ⊆ S) :
    Tendsto (fun q : ℂ × ℂ => slope h.test z q.1 - slope h.test z q.2)
      (𝓝[≠] z ×ˢ 𝓝[≠] z) (𝓝 0) := by
  rw [(schwartz_withSeminorms ℂ (Flat m) ℂ).tendsto_nhds]
  rintro ⟨k, n⟩ ε hε
  obtain ⟨K,hK⟩ := h.slope_bound hr hb k n
  have ht : Tendsto (fun a => dist a z) (𝓝[≠] z) (𝓝 0) := by
    simpa only [id_eq,dist_self] using
      ((continuous_id.dist (continuous_const (y := z))).tendsto z).mono_left
        (nhdsWithin_le_nhds (s := {z}ᶜ))
  have hs : Tendsto (fun q : ℂ × ℂ => K * (dist q.1 z + dist q.2 z))
      (𝓝[≠] z ×ˢ 𝓝[≠] z) (𝓝 0) := by
    simpa only [add_zero, mul_zero, Function.comp_def] using
      ((ht.comp tendsto_fst).add (ht.comp tendsto_snd)).const_mul K
  have hm : ∀ᶠ a in 𝓝[≠] z, a ∈ ball z R ∧ a ≠ z :=
    (eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr))).and
      self_mem_nhdsWithin
  filter_upwards [hs.eventually_lt_const hε, tendsto_fst.eventually hm,
    tendsto_snd.eventually hm] with q hε' h₁ h₂
  rw [sub_zero]
  exact (hK _ h₁.1 _ h₂.1 h₁.2 h₂.2).trans_lt hε'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem diff (L : 𝓢(Flat m,ℂ) →L[ℂ] E) {D : Set ℂ} (ho : IsOpen D) (hd : D ⊆ S) :
    DifferentiableOn ℂ (fun z => L (h.test z)) D := by
  intro z hz
  obtain ⟨R, hr, hb⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hz)
  let g := fun z => L (h.test z)
  have hm (a : ℂ) : L (slope h.test z a) = slope g z a := by
    rw [slope_def_module, map_smul, map_sub, slope_def_module]
  have hc : Cauchy (map (slope g z) (𝓝[≠] z)) := by
    rw [cauchy_map_iff', uniformity_eq_comap_nhds_zero_swapped, tendsto_comap_iff]
    have ht := (L.continuous.tendsto 0).comp (h.slopes hr (hb.trans hd))
    simpa only [Function.comp_def, map_sub, map_zero, hm] using ht
  obtain ⟨v, hv⟩ := cauchy_map_iff_exists_tendsto.mp hc
  exact (hasDerivAt_iff_tendsto_slope.mpr hv).differentiableAt.differentiableWithinAt

end UniqueCFT.Modular.Bisognano.RapidFamily
end
