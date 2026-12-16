module

public import UniqueCFT.Observation.Collision.Window
public import UniqueCFT.Observation.Collision.Assembly
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditioning at fixed removed coordinates

On each slice the remaining labels can occupy a subset of a product
of windows. The integration region is enlarged only after squaring the
conditional average. The conditioning observable is independent of the
remaining positions, while the windows may depend on every removed one.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Collision

open MeasureTheory Overlap

variable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]

/-- Integrate a uniform slice estimate over a set of removed positions
of volume at most `V²`. -/
theorem lpNorm_removed_le {ν₀ : Measure Y} [IsFiniteMeasure ν₀]
    {ν : Measure Z} [SigmaFinite ν] {F : Y × Z → ℝ} (hF : MemLp F 2 (ν₀.prod ν))
    {S : Set Y} (hS : MeasurableSet S) {V A : ℝ} (hV : 0 ≤ V) (hA : 0 ≤ A)
    (hvol : ν₀.real S ≤ V ^ 2) (hz : ∀ y ∉ S, ∀ z, F (y, z) = 0)
    (hs : ∀ y ∈ S, MemLp (fun z => F (y, z)) 2 ν →
      lpNorm (fun z => F (y, z)) 2 ν ≤ A) :
    lpNorm F 2 (ν₀.prod ν) ≤ V * A := by
  rw [lpNorm_two_prod hF, Real.sqrt_le_iff]
  refine ⟨mul_nonneg hV hA, ?_⟩
  have he : (∫ y in S, ∫ z, F (y, z) ^ 2 ∂ν ∂ν₀) =
      ∫ y, ∫ z, F (y, z) ^ 2 ∂ν ∂ν₀ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by simp [hz y hy]
  rw [← he, mul_pow]
  calc
    _ ≤ ∫ _ in S, A ^ 2 ∂ν₀ := by
      apply integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
        (integrable_const _)
      filter_upwards [ae_restrict_mem hS, ae_restrict_of_ae hF.aestronglyMeasurable.prodMk_left,
        ae_restrict_of_ae hF.integrable_sq.prod_right_ae] with y hy hm hi
      have h := hs y hy ((memLp_two_iff_integrable_sq hm).mpr hi)
      rw [lpNorm_two_eq_sqrt hm, Real.sqrt_le_iff] at h
      exact h.2
    _ = ν₀.real S * A ^ 2 := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hvol (sq_nonneg _)

variable {B Ω X : Type*} [MeasurableSpace B] [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [MeasurableSpace X]
    {m : ℕ}

/-- Data left by conditioning inside a fixed cluster box. Only the
pointwise domination on the enlarged windows is required. -/
def Slice (ρ : Measure B) (p : B → Ω → ℝ) (ξ : Ω → X → ℝ) (μ : Measure X)
    (γ c K a : ℝ) (w : Fin m → ℝ) (F : B × (Fin m → X) → ℝ) : Prop :=
  ∃ (A : B → Ω → ℝ) (W : Fin m → Set X),
    (∀ s, Measurable (fun b => A b s)) ∧ (∀ b s, |A b s| ≤ a) ∧
    (∀ i, MeasurableSet (W i)) ∧
    (∀ i, Window ρ p ξ γ c K (μ.restrict (W i)) (w i)) ∧
    (∀ b x, x ∉ Set.univ.pi W → F (b, x) = 0) ∧
    (∀ b x, x ∈ Set.univ.pi W →
      |F (b, x)| ≤ |weightedMoment (p b) (A b) ξ x|)

variable {ρ : Measure B} [IsProbabilityMeasure ρ] {p : B → Ω → ℝ}
    {ξ : Ω → X → ℝ} {μ : Measure X} [IsFiniteMeasure μ]
    {γ c K a : ℝ} {w : Fin m → ℝ}

theorem Slice.bound {F : B × (Fin m → X) → ℝ} (hs : Slice ρ p ξ μ γ c K a w F)
    (mp : ∀ s, Measurable (fun b => p b s)) (hp : ∀ b s, 0 ≤ p b s)
    (hp1 : ∀ b, ∑ s, p b s = 1) (ha : 0 ≤ a) (hc : 0 < c) (hK : 1 ≤ K)
    (hF : MemLp F 2 (ρ.prod (Measure.pi (fun _ : Fin m => μ)))) :
    lpNorm F 2 (ρ.prod (Measure.pi (fun _ : Fin m => μ))) ≤
      labelConstant K c ^ m * Real.sqrt (m.factorial : ℝ) * a * ∏ i, w i ^ kappa γ := by
  obtain ⟨A, W, mA, hA, mW, hw, hz, h⟩ := hs
  obtain ⟨hi, hb⟩ := weightedMoment_bound mp hp hp1 mA hA ha hc hK hw
  rw [lpNorm_two_prod hF]
  refine (Real.sqrt_le_sqrt ?_).trans hb
  apply integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) hi
  apply Filter.Eventually.of_forall
  intro b
  have he := setIntegral_eq_integral_of_forall_compl_eq_zero
    (μ := Measure.pi (fun _ : Fin m => μ)) (s := Set.univ.pi W)
    (f := fun x => F (b, x) ^ 2) (fun x hx => by simp [hz b x hx])
  dsimp only
  rw [← he, Measure.restrict_pi_pi]
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (integral_weightedMoment_sq (p b) (A b) (fun i => (hw i).integrable)).1
  rw [← Measure.restrict_pi_pi]
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi mW)] with x hx
  exact sq_le_sq.mpr (h b x hx)

/-- Apply the weighted moment estimate on each slice and then integrate
the removed coordinates. No choice of conditional weights measurable in
the removed coordinates is required. -/
theorem bound_of_slices {ν₀ : Measure Y} [IsFiniteMeasure ν₀]
    {F : Y × B × (Fin m → X) → ℝ} {S : Set Y} {V : ℝ}
    (mp : ∀ s, Measurable (fun b => p b s)) (hp : ∀ b s, 0 ≤ p b s)
    (hp1 : ∀ b, ∑ s, p b s = 1) (ha : 0 ≤ a) (hc : 0 < c) (hK : 1 ≤ K)
    (hw : ∀ i, 0 < w i) (hV : 0 ≤ V) (hS : MeasurableSet S)
    (hvol : ν₀.real S ≤ V ^ 2)
    (hF : MemLp F 2 (ν₀.prod (ρ.prod (Measure.pi (fun _ : Fin m => μ)))))
    (hz : ∀ y ∉ S, ∀ z, F (y, z) = 0)
    (hs : ∀ y ∈ S, Slice ρ p ξ μ γ c K a w (fun z => F (y, z))) :
    lpNorm F 2 (ν₀.prod (ρ.prod (Measure.pi (fun _ : Fin m => μ)))) ≤
      V * (labelConstant K c ^ m * Real.sqrt (m.factorial : ℝ) *
        a * ∏ i, w i ^ kappa γ) := by
  refine lpNorm_removed_le hF hS hV ?_ hvol hz fun y hy => (hs y hy).bound mp hp hp1 ha hc hK
  have h₁ := labelConstant_nonneg (K := K) (c := c)
  exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ =>
    Real.rpow_nonneg (hw i).le _)

end UniqueCFT.Observation.Collision
end
