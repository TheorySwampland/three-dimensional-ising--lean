module

public import UniqueCFT.Conformal.ObservationBoundSignalDose
public import UniqueCFT.Lattice.TwoPoint.Profile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The physical diameter and single-site dose estimates for the actual
all-even sampler. Extra sites outside the signal support are permitted. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D Sampling
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius axialCorrelation)
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {S : Finset Site}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {L : E →ₗᵢ[ℝ] ProfileSpace} {u : ↥S → E}
  {D : Set (Point 2)} {dose : Point 2 → ℝ} {a Δ h R : ℝ} {P : Grid a}

theorem SignalVectors.exists_point (hu : SignalVectors ν p P dose Δ h L u)
    {z : ↥S} (hz : u z ≠ 0) :
    ∃ x, dose x ≠ 0 ∧ P.site (specialMap (timeParameter h) x) = z.val := by
  by_contra! he
  have hzero (x : Point 2) : siteProfile ν p P dose Δ h z.val x = 0 := by
    by_cases hx : dose x = 0
    · simp [siteProfile, hx]
    · simp [siteProfile, he x hx]
  have h := inner_self_ne_zero (𝕜 := ℝ) |>.mpr hz
  rw [inner_of_profiles (L := L) (hu z) (hu z)] at h
  simp only [hzero, zero_mul, integral_zero, ne_eq, not_true_eq_false] at h

theorem SignalVectors.point_bound (hu : SignalVectors ν p P dose Δ h L u)
    (hd : CompactDose D dose)
    (himage : ∀ x ∈ D, ‖specialMap (timeParameter h) x‖ ≤ R)
    {z : ↥S} (hz : u z ≠ 0) : ‖latticePoint a z.val‖ ≤ a + R := by
  obtain ⟨x, hx, he⟩ := hu.exists_point hz
  have hD : x ∈ D := by_contra fun hn => hx (hd.outside x hn)
  rw [← he]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add (P.close _) (himage x hD))

variable {m : ℕ} {hm : 0 < m}

theorem SignalVectors.diameter (hu : SignalVectors ν p (evenGrid hm) dose Δ h L u)
    (hd : CompactDose D dose)
    (himage : ∀ x ∈ D, ‖specialMap (timeParameter h) x‖ ≤ R)
    (i j : ↥S) (hi : u i ≠ 0) (hj : u j ≠ 0) :
    (latticeRadius (j.val - i.val) : ℝ) ≤ 2 * (1 + R) * (m : ℝ) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ := zero_lt_one.trans_le hm'
  have hmi : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm'
  have hi' := hu.point_bound hd himage hi
  have hj' := hu.point_bound hd himage hj
  have h := dist_le_norm_add_norm (latticePoint (m : ℝ)⁻¹ j.val) (latticePoint (m : ℝ)⁻¹ i.val)
  rw [site_distance (inv_pos.mpr hm₀)] at h
  rw [mul_comm _ (m : ℝ), ← inv_mul_le_iff₀ hm₀]
  exact h.trans (by linarith only [hi', hj', hmi])

theorem SignalVectors.dose_le (hu : SignalVectors ν p (evenGrid hm) dose Δ h L u)
    (hd : CompactDose D dose) (hreg : ∀ x ∈ D, 0 < specialDenom (timeParameter h) x)
    {K C : ℝ} (hK : 0 < K) (hw : ∀ x, imageDose dose Δ (timeParameter h) x ≤ K)
    (hC : 0 < C) (hn : axialCorrelation ν m / normalization ν p (m : ℝ)⁻¹ ^ 2 ≤ C)
    (z : ↥S) : ‖u z‖ ^ 2 ≤ 8 * K * C / Overlap.varianceScale ν m := by
  have hm₀ : (0 : ℝ) < m := by positivity
  have hv := Overlap.varianceScale_pos ν hm₀
  by_cases hz : u z = 0
  · rw [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    positivity
  obtain ⟨x, _, he⟩ := hu.exists_point hz
  have hvol : volume {y | (evenGrid hm).site y = z.val} =
      ENNReal.ofReal (2 / (m : ℝ)) ^ 3 := by
    rw [← he]
    exact volume_evenGrid_fiber hm (Tiling.sampleLabel m (specialMap (timeParameter h) x))
  have hfin : volume {y | (evenGrid hm).site y = z.val} ≠ ⊤ := by rw [hvol]; finiteness
  refine (hu.norm_sq_le_volume hd hreg hK.le hw z hfin).trans ?_
  rw [measureReal_def, hvol, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity),
    le_div_iff₀ hv]
  unfold Overlap.varianceScale
  rw [Nat.floor_natCast]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 8 * K))
  rw [inv_pow, div_pow, div_eq_mul_inv (axialCorrelation ν m)]
  apply le_of_eq
  field_simp
  ring

theorem SignalVectors.boundedReadout (hu : SignalVectors ν p (evenGrid hm) dose Δ h L u)
    (hd : CompactDose D dose) (hreg : ∀ x ∈ D, 0 < specialDenom (timeParameter h) x)
    (himage : ∀ x ∈ D, ‖specialMap (timeParameter h) x‖ ≤ R)
    {K C : ℝ} (hK : 0 < K) (hw : ∀ x, imageDose dose Δ (timeParameter h) x ≤ K)
    (hC : 0 < C) (hn : axialCorrelation ν m / normalization ν p (m : ℝ)⁻¹ ^ 2 ≤ C) :
    BoundedReadout ν (m : ℝ) (2 * (1 + R)) (8 * K * C) u :=
  ⟨hu.orthogonal, hu.diameter hd himage, hu.dose_le hd hreg hK hw hC hn⟩

end UniqueCFT.Observation.Spin
end
