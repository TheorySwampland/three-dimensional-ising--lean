module

public import UniqueCFT.Lattice.Report.Response.Bit
public import UniqueCFT.Lattice.Report.Response.Calibration
import UniqueCFT.Lattice.Mirror.Limit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pass the magnetic response through a bounded odd profile. The error
is quadratic in the gain and only the second window moment enters. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Response

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {r R a K B : ℝ} {f : RealTest} {L : Functional}

theorem Calibrated.profile_error_bound (h : Calibrated ν r a K L) (hk : 0 < K)
    {U : SpinConfiguration → ℝ} (hu : Mixing.SpinLocal (Annulus.core r a) U)
    (hb : (∫ σ, (U σ)^2 ∂ν.val.toMeasure) ≤ B) (t : ℝ) :
    |t * L U - L (fun σ => profile (t * U σ))| ≤ K * ((t^2 / 2) * B) := by
  let E : SpinConfiguration → ℝ := t • U - (fun σ => profile (t * U σ))
  have he : Mixing.SpinLocal (Annulus.core r a) E := by
    intro σ τ hστ
    simp only [E, Pi.sub_apply, Pi.smul_apply, hu σ τ hστ]
  have hl : L E = t * L U - L (fun σ => profile (t * U σ)) := by
    rw [show E = t • U - (fun σ => profile (t * U σ)) from rfl, map_sub, map_smul, smul_eq_mul]
  rw [← hl]
  apply (h.bound E he).trans
  apply mul_le_mul_of_nonneg_left _ hk.le
  have h₂ : Mixing.SpinLocal (Annulus.core r a) (fun σ => (U σ)^2) :=
    fun σ τ hστ => congrArg (· ^ 2) (hu σ τ hστ)
  calc
    _ ≤ ∫ σ, (t^2 / 2) * (U σ)^2 ∂ν.val.toMeasure := by
      refine integral_mono (he.abs.integrable ν.val) ((h₂.integrable ν.val).const_mul _) ?_
      intro σ
      apply (profile_error (t * U σ)).trans_eq
      rw [mul_pow]
      ring
    _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem Calibrated.upper (h : Calibrated ν r a K L) (hk : 0 < K)
    {U : SpinConfiguration → ℝ} (hu : Mixing.SpinLocal (Annulus.core r a) U)
    (hb : ∀ σ, |U σ| ≤ 1) : L U ≤ K := by
  apply (le_abs_self _).trans
  apply (h.bound U hu).trans
  apply mul_le_of_le_one_right hk.le
  exact (integral_mono (hu.abs.integrable ν.val) (integrable_const 1) hb).trans_eq (by simp)

/-- The same odd bit works for every sufficiently fine mesh and every
signed calibration of the surrounding cell with the stated bound. -/
theorem positive_profile (ν : CriticalState) (p : NormalizationTest) (hr : 0 < r)
    (hf : IsUnitBumpAt f 0 r) (hk : 0 < K) :
    ∃ t > 0, ∃ c > 0, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ R ≥ r, ∀ L, Calibrated ν R a K L →
      c ≤ L (fun σ => profile (t * normalizedMagnetization ν p a σ f)) ∧
      L (fun σ => profile (t * normalizedMagnetization ν p a σ f)) ≤ K := by
  obtain ⟨b,hb,hw⟩ := positive_window ν p hr hf
  obtain ⟨B,hB,hs⟩ := window_second ν p hf
  let t := b / (K * B)
  have ht : 0 < t := div_pos hb (mul_pos hk hB)
  have he : K * ((t^2 / 2) * B) = t * b / 2 := by
    unfold t
    field_simp
  refine ⟨t,ht,t*b/2,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin, hw, hs] with a ha hw hs
  intro R hR L h
  change 0 < a at ha
  have hl := h.restrict ha hR
  have hu := window_local ν p hr ha hf
  constructor
  · have h₁ := mul_le_mul_of_nonneg_left (hw K L hl) ht.le
    have h₂ := (abs_le.mp (hl.profile_error_bound hk hu hs t)).2
    linarith only [h₁,h₂,he]
  · apply hl.upper hk
    · intro σ τ hστ
      exact congrArg (fun u => profile (t * u)) (hu σ τ hστ)
    · exact fun _ => (profile_bound _).trans (by norm_num)

end UniqueCFT.Report.Response
end
