module

public import UniqueCFT.Observation.MaskReplacement
public import UniqueCFT.Observation.Entropy.UpperLimit

/-! Pass from microscopic estimates for each deterministic mask to
simultaneous screening and correction estimates on a fixed grid.
The finite sets are fixed before the microscopic parameter tends to its
limit. No uniformity in the number of masks is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open Filter MeasureTheory

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]

/-- Upper limit of first absolute moments with the integrability witness. -/
def LimAbsMoment (l : Filter ι) (μ : ∀ i, Measure (Ω i)) (X : ∀ i, Ω i → ℝ) (E : ℝ) : Prop :=
  ∀ B > E, ∀ᶠ i in l, Integrable (X i) (μ i) ∧ (∫ x, |X i x| ∂μ i) ≤ B

variable {l : Filter ι} {μ : ∀ i, Measure (Ω i)} {X Y : ∀ i, Ω i → ℝ} {E B : ℝ}

theorem LimAbsMoment.mono (h : LimAbsMoment l μ X E) (he : E ≤ B) : LimAbsMoment l μ X B :=
  fun _ hB => h _ (he.trans_lt hB)

theorem LimAbsMoment.sub (hx : LimAbsMoment l μ X E) (hy : LimAbsMoment l μ Y B) :
    LimAbsMoment l μ (fun i x => X i x - Y i x) (E + B) := by
  intro C hc
  let ε := (C - (E + B)) / 2
  filter_upwards [hx (E + ε) (by unfold ε; linarith),
    hy (B + ε) (by unfold ε; linarith)] with i hi hj
  exact ⟨hi.1.sub hj.1, (integral_abs_sub_le hi.1 hj.1 hi.2 hj.2).trans_eq
    (by unfold ε; ring)⟩

theorem LimL2Bound.limAbsMoment [∀ i, IsProbabilityMeasure (μ i)] (h : LimL2Bound l μ X E) :
    LimAbsMoment l μ X E := by
  intro C hc
  filter_upwards [h C hc] with i hi
  exact ⟨hi.memLp.integrable (by norm_num),
    integral_abs_le_of_sq hi.memLp hi.nonneg hi.integral_le⟩

namespace Tiling.MaskedContrast

variable {N M K : ℕ} {s : Scale} {D : ∀ i, MaskedContrast N M K (Ω i)} {B₀ : ℝ}

/-- Each mask and each physical cell may use its own microscopic
threshold. This is sufficient even if the sample space changes. -/
structure LimReplacement (s : Scale) (l : Filter ι) (μ : ∀ i, Measure (Ω i))
    (D : ∀ i, MaskedContrast N M K (Ω i)) (B : ℝ) : Prop where
  full : ∀ S, ∀ᶠ i in l, MemLp ((D i).full ((gridMask N M K).region S)) 2 (μ i)
  localized : ∀ (p : ↥(grid N K)) S,
    ∀ᶠ i in l, MemLp ((D i).localized p ((gridMask N M K).region S)) 2 (μ i)
  corrected : ∀ (p : ↥(grid N K)) S,
    ∀ᶠ i in l, MemLp ((D i).corrected p ((gridMask N M K).region S)) 2 (μ i)
  screen : ∀ p : ↥(grid N K), p.val ∉ frozen N M K → ∀ S, p ∉ S →
    let E := (gridMask N M K).region S
    LimAbsMoment l μ (fun i => change (D i).full ((gridMask N M K).cell p) E -
      change ((D i).localized p) ((gridMask N M K).cell p) E) (B * s.M ^ (-(s.j : ℝ)))
  correction : ∀ p : ↥(grid N K), p.val ∉ frozen N M K → ∀ S,
    let E := (gridMask N M K).region S
    LimAbsMoment l μ (fun i => (D i).localized p E - (D i).corrected p E)
      (B * (s.M ^ 5 * (layerRadius (p.val.1 - 1) / s.N * s.L * s.h ^ 2) ^ (1 - s.δ)) / 2)

/-- Enlarge only the numerical constant while keeping the mesh, the
deformation parameter, the localization radius and every mask fixed. -/
theorem LimReplacement.eventually (hr : LimReplacement s l μ D B₀) (hB : B₀ < B) :
    ∀ᶠ i in l, (D i).Replacement s (μ i) B := by
  have hm := s.M_pos
  have hn := s.N_pos
  have hl := s.L_pos
  have hh := s.hh
  have hs : ∀ᶠ i in l, ∀ p : ↥(grid N K), p.val ∉ frozen N M K → ∀ S, p ∉ S →
      let E := (gridMask N M K).region S
      (∫ x, |change (D i).full ((gridMask N M K).cell p) E x -
        change ((D i).localized p) ((gridMask N M K).cell p) E x| ∂μ i) ≤
          B * s.M ^ (-(s.j : ℝ)) := by
    refine eventually_all.mpr fun p => eventually_all.mpr fun hp =>
      eventually_all.mpr fun S => eventually_all.mpr fun hS => ?_
    exact (hr.screen p hp S hS _ (mul_lt_mul_of_pos_right hB (by positivity))).mono fun _ hi => hi.2
  have hc : ∀ᶠ i in l, ∀ p : ↥(grid N K), p.val ∉ frozen N M K → ∀ S,
      let E := (gridMask N M K).region S
      (∫ x, |(D i).localized p E x - (D i).corrected p E x| ∂μ i) ≤
        B * (s.M ^ 5 * (layerRadius (p.val.1 - 1) / s.N * s.L * s.h ^ 2) ^ (1 - s.δ)) / 2 := by
    refine eventually_all.mpr fun p => eventually_all.mpr fun hp => eventually_all.mpr fun S => ?_
    have hp' : 0 < layerRadius (p.val.1 - 1) := by unfold layerRadius; positivity
    exact (hr.correction p hp S _ (div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_right hB (by positivity)) (by norm_num))).mono fun _ hi => hi.2
  filter_upwards [eventually_all.mpr hr.full, eventually_all.mpr fun p => eventually_all.mpr
      (hr.localized p), eventually_all.mpr fun p => eventually_all.mpr (hr.corrected p),
    hs, hc] with i h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁, h₂, h₃, h₄, h₅⟩

end Tiling.MaskedContrast

end UniqueCFT.Observation
end
