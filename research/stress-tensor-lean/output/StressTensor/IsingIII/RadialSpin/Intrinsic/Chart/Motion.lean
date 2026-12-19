module

public import StressTensor.IsingIII.RadialSpin.Intrinsic.Chart.Real
public import UniqueCFT.Conformal.Radial.Cubic
public import UniqueCFT.Conformal.Radial.FactorAction
import Mathlib.Tactic.Linarith

/-! The oriented ball chart first rotates by a half turn in the first
two coordinates, then uses the radial chart and doubles the result.
These operations preserve the relevant boundary subspaces. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open MeasureTheory UniqueCFT UniqueCFT.Radial UniqueCFT.Coupling
open UniqueCFT.GNS.Spectrum UniqueCFT.Entropy.Kosaki
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} {φ : TemperedField ≃ᵐ TemperedField}
    (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hm : MeasurePreserving φ μ.toMeasure μ.toMeasure)
    (h : Kelvin.Reads μ Δ φ) (he : φ.symm = φ)
    (hs : IsScaleCovariant μ Δ)

def scaleSample (Δ t : ℝ) : TemperedField ≃ᵐ TemperedField where
  toFun := sample Δ t
  invFun := sample Δ (-t)
  left_inv ω := by rw [← sample_add, add_neg_cancel, sample_zero]
  right_inv ω := by rw [← sample_add, neg_add_cancel, sample_zero]
  measurable_toFun := (sample Δ t).continuous.measurable
  measurable_invFun := (sample Δ (-t)).continuous.measurable

/-- Pulling a reading back by this sample map moves its support by k. -/
def kSample (Δ : ℝ) (φ : TemperedField ≃ᵐ TemperedField) :
    TemperedField ≃ᵐ TemperedField :=
  (((scaleSample Δ (-Real.log 2)).trans (Chart.sample φ)).trans
    (mirror (Radial.axis 1)).sample).trans (mirror (Radial.axis 0)).sample

theorem kSample_apply (Δ : ℝ) (φ : TemperedField ≃ᵐ TemperedField) (ω : TemperedField) :
    kSample Δ φ ω = (mirror (Radial.axis 0)).sample ((mirror (Radial.axis 1)).sample
      (Chart.sample φ (sample Δ (-Real.log 2) ω))) := rfl

include hμ hm hs in
theorem kSample_preserving : MeasurePreserving (kSample Δ φ) μ.toMeasure μ.toMeasure :=
  ((mirror (Radial.axis 0)).preserving hμ).comp (((mirror (Radial.axis 1)).preserving hμ).comp
    ((Chart.preserving hμ hm).comp (sample_preserving hs (-Real.log 2))))

theorem kPull_factor (x : Ambient μ) :
    recordPull ℝ (kSample_preserving hμ hm hs) x =
      move hs (-Real.log 2) (Chart.pull hμ hm
        (reflectLp hμ (Radial.axis 1) (reflectLp hμ (Radial.axis 0) x))) := by
  let h₀ := (mirror (Radial.axis 0)).preserving hμ
  let h₁ := (mirror (Radial.axis 1)).preserving hμ
  let hc := Chart.preserving hμ hm
  let hd := sample_preserving hs (-Real.log 2)
  change pull (h₀.comp (h₁.comp (hc.comp hd))) x = pull hd (pull hc (pull h₁ (pull h₀ x)))
  rw [pull_comp, pull_comp, pull_comp]

theorem move_positive (t : ℝ) {x : Ambient μ} (hx : x ∈ localSpace μ positiveTime) :
    move hs t x ∈ localSpace μ positiveTime := by
  refine localSpace_mono μ ?_ (move_local hs t hx)
  rintro _ ⟨p, hp, rfl⟩
  exact mul_pos (Real.exp_pos _) (show 0 < p 0 from hp)

theorem move_negative (t : ℝ) {x : Ambient μ} (hx : x ∈ localSpace μ Wick.negativeTime) :
    move hs t x ∈ localSpace μ Wick.negativeTime := by
  refine localSpace_mono μ ?_ (move_local hs t hx)
  rintro _ ⟨p, hp, rfl⟩
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) (show p 0 < 0 from hp)

include hμ in
theorem move_mem_plane (t : ℝ) (x : Ambient μ) :
    move hs t x ∈ realPlane μ ↔ x ∈ realPlane μ := by
  have hsep : GermSeparation (realPlane μ) (localSpace μ positiveTime)
      (localSpace μ Wick.negativeTime) := Wick.separates hμ
  have heq := hsep.inf (Wick.plane_below hμ) (Wick.plane_below_negative hμ)
  have hm' (s : ℝ) {y : Ambient μ} (hy : y ∈ realPlane μ) : move hs s y ∈ realPlane μ := by
    rw [← heq] at hy ⊢
    exact ⟨move_positive hs s hy.1, move_negative hs s hy.2⟩
  refine ⟨fun hx => ?_, hm' t⟩
  simpa only [← move_add, neg_add_cancel, move_zero] using hm' (-t) hx

include h in
theorem kPull_inside {x : Ambient μ} (hx : x ∈ localSpace μ (inside 1)) :
    recordPull ℝ (kSample_preserving hμ hm hs) x ∈ localSpace μ positiveTime := by
  rw [kPull_factor hμ hm hs]
  exact move_positive hs _ (Chart.pull_local hμ hm h Chart.inside_iff
    (reflectLp_inside hμ _ (reflectLp_inside hμ _ hx)))

include h in
theorem kPull_outside {x : Ambient μ} (hx : x ∈ localSpace μ (outside 1)) :
    recordPull ℝ (kSample_preserving hμ hm hs) x ∈ localSpace μ Wick.negativeTime := by
  rw [kPull_factor hμ hm hs]
  exact move_negative hs _ (Chart.pull_local hμ hm h Chart.outside_iff
    (reflectLp_outside hμ _ (reflectLp_outside hμ _ hx)))

include h he in
theorem kPull_mem (x : Ambient μ) :
    recordPull ℝ (kSample_preserving hμ hm hs) x ∈ realPlane μ ↔ x ∈ sphere μ := by
  have href (w : Point 2) (y : Ambient μ) : reflectLp hμ w y ∈ sphere μ ↔ y ∈ sphere μ := by
    have hr {z : Ambient μ} (hz : z ∈ sphere μ) : reflectLp hμ w z ∈ sphere μ :=
      ⟨reflectLp_inside hμ _ hz.1, reflectLp_outside hμ _ hz.2⟩
    exact ⟨fun hy => by simpa only [reflectLp_twice] using hr hy, hr⟩
  rw [kPull_factor hμ hm hs, move_mem_plane hμ hs, chartPull_mem hμ hm h he, href, href]

def kReal : Space μ ≃ₗᵢ[ℝ] ↥(realPlane μ) :=
  onRecords (recordPull ℝ (kSample_preserving hμ hm hs)) (kPull_mem hμ hm h he hs)

theorem kReal_val (x : Space μ) :
    (kReal hμ hm h he hs x).val = recordPull ℝ (kSample_preserving hμ hm hs) x.val := rfl

theorem kReal_ae (x : Space μ) :
    (kReal hμ hm h he hs x).val =ᵐ[μ.toMeasure] x.val ∘ kSample Δ φ :=
  recordPull_ae (kSample_preserving hμ hm hs) x.val

theorem kReal_vacuum :
    (kReal hμ hm h he hs (Radial.vacuum μ)).val = Lp.const 2 μ.toMeasure (1 : ℝ) :=
  recordPull_const (kSample_preserving hμ hm hs) (1 : ℝ)

theorem kReal_project (x : Ambient μ) :
    kReal hμ hm h he hs ((sphere μ).orthogonalProjectionOnto x) =
      (realPlane μ).orthogonalProjectionOnto (recordPull ℝ (kSample_preserving hμ hm hs) x) :=
  onRecords_project _ (kPull_mem hμ hm h he hs) x

end StressTensor.IsingIII.RadialSpin.Intrinsic
end
