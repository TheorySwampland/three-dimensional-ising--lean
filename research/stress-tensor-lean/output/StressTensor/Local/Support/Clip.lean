module

public import StressTensor.Local.Support.Domain
import Mathlib.Tactic.Linarith

/-! Restriction to the limiting open cube and control of the projection
onto any family of functions supported within one boundary collar. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Support

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open scoped Topology RealInnerProductSpace

def clip (S : Set (Point 2)) (hS : MeasurableSet S) (v : Grid.Physical) : Grid.Physical :=
  ((Lp.memLp v).indicator hS.nullMeasurableSet).toLp _

theorem clip_ae (S : Set (Point 2)) (hS : MeasurableSet S) (v : Grid.Physical) :
    clip S hS v =ᵐ[volume] S.indicator v :=
  ((Lp.memLp v).indicator hS.nullMeasurableSet).coeFn_toLp

theorem clip_dist (S : Set (Point 2)) (hS : MeasurableSet S) (v w : Grid.Physical) :
    dist (clip S hS v) (clip S hS w) ≤ dist v w := by
  rw [dist_eq_norm, dist_eq_norm]
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [Lp.coeFn_sub (clip S hS v) (clip S hS w), Lp.coeFn_sub v w,
    clip_ae S hS v, clip_ae S hS w] with x hs ht hv hw
  rw [hs,ht,Pi.sub_apply,Pi.sub_apply,hv,hw]
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx,Set.indicator_of_mem hx]
  rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, sub_self, norm_zero]
  exact norm_nonneg _

def inside (R : ℝ) (v : Grid.Physical) : Grid.Physical :=
  clip {x | ‖x‖ < R} (isOpen_lt continuous_norm continuous_const).measurableSet v

theorem inside_ae (R : ℝ) (v : Grid.Physical) :
    inside R v =ᵐ[volume] {x : Point 2 | ‖x‖ < R}.indicator v := clip_ae _ _ _

def band (R δ : ℝ) (ψ : RealTest) := clip (shell R δ) (shell_measurable R δ) (ψ.toLp 2 volume)

theorem band_ae (R δ : ℝ) (ψ : RealTest) :
    band R δ ψ =ᵐ[volume] (shell R δ).indicator ψ := by
  filter_upwards [clip_ae _ (shell_measurable R δ) (ψ.toLp 2 volume), ψ.coeFn_toLp 2 volume]
    with x hx h
  change clip _ _ _ x = _
  rw [hx, Set.indicator, Set.indicator, h]

theorem band_limit (R : ℝ) (ψ : RealTest) :
    Tendsto (fun δ => ‖band R δ ψ‖) (𝓝 0) (𝓝 0) := by
  have he (δ : ℝ) : (∫ x, (shell R δ).indicator (fun y => (ψ y)^2) x)
      = ‖band R δ ψ‖^2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [band_ae R δ ψ] with x hx
    rw [Real.inner_apply,hx]
    by_cases h : x ∈ shell R δ
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, sq]
    rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
  simpa only [he, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using (shell_limit ψ R).sqrt

variable {R δ : ℝ} {ψ φ : RealTest}

theorem inside_bound (hδ : 0 < δ)
    (hφ : tsupport (φ : Point 2 → ℝ) ⊆ {x | ‖x‖ < R})
    (h₁ : ∀ x, ‖x‖ ≤ R-δ → φ x = ψ x) (h₂ : ∀ x, |ψ x - φ x| ≤ |ψ x|) :
    dist (inside R (ψ.toLp 2 volume)) (φ.toLp 2 volume) ≤ ‖band R δ ψ‖ := by
  rw [dist_eq_norm]
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [Lp.coeFn_sub (inside R (ψ.toLp 2 volume)) (φ.toLp 2 volume),
    inside_ae R (ψ.toLp 2 volume), ψ.coeFn_toLp 2 volume, φ.coeFn_toLp 2 volume,
    band_ae R δ ψ] with x he hu hv hw hb
  rw [he, Pi.sub_apply, hu, hw, hb]
  by_cases hx : ‖x‖ < R
  · rw [Set.indicator_of_mem (show x ∈ {x : Point 2 | ‖x‖ < R} from hx), hv]
    by_cases ht : x ∈ shell R δ
    · rw [Set.indicator_of_mem ht]
      exact h₂ x
    have hc : ‖x‖ ≤ R-δ := by
      change ¬|‖x‖ - R| ≤ δ at ht
      rw [abs_le] at ht
      by_contra h
      exact ht ⟨by linarith only [h], by linarith only [hδ,hx]⟩
    rw [h₁ x hc, sub_self, norm_zero]
    exact norm_nonneg _
  have hz : φ x = 0 := by_contra fun h => hx (hφ (subset_tsupport _ h))
  rw [Set.indicator_of_notMem (show x ∉ {x : Point 2 | ‖x‖ < R} from hx), hz, sub_self, norm_zero]
  exact norm_nonneg _

theorem projection_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (U : E →ₗᵢ[ℝ] Grid.Physical)
    (hout : ∀ z, ∀ᵐ x ∂volume, R + δ < ‖x‖ → U z x = 0)
    (h₁ : ∀ x, ‖x‖ ≤ R-δ → φ x = ψ x) (h₂ : ∀ x, |ψ x - φ x| ≤ |ψ x|) :
    dist (project U (ψ.toLp 2 volume)) (project U (φ.toLp 2 volume)) ≤ ‖band R δ ψ‖ := by
  let w := ψ.toLp 2 volume - φ.toLp 2 volume
  let e := clip (shell R δ) (shell_measurable R δ) w
  have hw : w =ᵐ[volume] fun x => ψ x - φ x := by
    filter_upwards [Lp.coeFn_sub (ψ.toLp 2 volume) (φ.toLp 2 volume), ψ.coeFn_toLp 2 volume,
      φ.coeFn_toLp 2 volume] with x he hψ hφ
    change (ψ.toLp 2 volume - φ.toLp 2 volume) x = _
    rw [he, Pi.sub_apply, hψ, hφ]
  have he : e =ᵐ[volume] (shell R δ).indicator w := clip_ae _ _ _
  have hp : project U w = project U e := by
    apply ext_inner_right ℝ
    intro z
    rw [project_inner, project_inner, L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [he, hw, hout z] with x hx hx' hz
    rw [hx]
    by_cases h : x ∈ shell R δ
    · rw [Set.indicator_of_mem h]
    rw [Set.indicator_of_notMem h, hx', Real.inner_apply, Real.inner_apply]
    rcases lt_or_ge (R+δ) ‖x‖ with ha | ha
    · rw [hz ha, mul_zero, mul_zero]
    have hc : ‖x‖ ≤ R-δ := by
      by_contra hn
      apply h
      change |‖x‖-R| ≤ δ
      rw [abs_le]
      constructor <;> linarith
    rw [h₁ _ hc, sub_self]
  rw [dist_eq_norm, ← map_sub, hp]
  refine (project_norm U e).trans (Lp.norm_le_norm_of_ae_le ?_)
  filter_upwards [he, hw, band_ae R δ ψ] with x hx hx' hb
  rw [hx, hb]
  by_cases h : x ∈ shell R δ
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, hx']
    exact h₂ x
  rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]

end StressTensor.Local.Support
end
