module

public import UniqueCFT.Conformal.ObservationBoundCellProfile
public import UniqueCFT.Conformal.ObservationBoundRangeBox
public import UniqueCFT.Conformal.Deformation.Stage
public import UniqueCFT.Lattice.Overlap.Localized.Profile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Local weights for arrays in the original physical coordinates.
The support may include distant layers with much higher signal strength.
Only amplitudes within 64 patch widths are used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation

open MeasureTheory QFTInfra.Foundation Sampling Overlap Spin
open QFTModel.Ising3D hiding latticePoint
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint axialCorrelation)
open scoped RealInnerProductSpace Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure (Point 2)} {D S : Finset Site}
    {L : E →ₗᵢ[ℝ] Lp ℝ 2 μ} {v : ↥S → E}
    {ν : CriticalState} {p : NormalizationTest} {Δ M r w W K : ℝ}
    {P : Grid M⁻¹} {z b c x₀ : Point 2} {φ d : Point 2 → ℝ}

theorem patchProfile_orthogonal
    (hv : ∀ i : ↥S, ⇑(L (v i)) =ᵐ[μ] patchProfile ν p Δ P d z b c φ i.val) :
    Signal.Orthogonal v := by
  intro i j hij
  rw [inner_profiles (hv i) (hv j)]
  apply integral_eq_zero_of_ae
  filter_upwards with x
  by_cases he : P.site (patchMap z b c φ x) = i.val
  · have hj : P.site (patchMap z b c φ x) ≠ j.val :=
      fun hj => hij (Subtype.ext (he.symm.trans hj))
    simp [patchProfile,hj]
  · simp [patchProfile,he]

/-- Rounded sites are expressed in the units of the layer. No map
of the ambient measure is needed for this support statement. -/
theorem patchProfile_support (D : Finset Site) (hr : 0 < r)
    (hu : ∀ᵐ x ∂μ, d x ≠ 0 → ‖x-z‖ ≤ W)
    (hv : ∀ i : ↥S, ⇑(L (v i)) =ᵐ[μ] patchProfile ν p Δ P d z b c φ i.val) :
    CellSupport μ {x | ‖x-z‖ ≤ W} (fun x => r⁻¹ • patchMap z b c φ x)
      (r*M) (fun i => ⇑(L (boxArray D v i))) := by
  intro i
  by_cases hi : i.val ∈ S
  · simp only [boxArray,extendDirection,hi,↓reduceDIte]
    filter_upwards [hv ⟨i.val,hi⟩,hu] with x he hx
    rw [he]
    intro hn
    have hd : d x ≠ 0 := fun hd => hn (by simp [patchProfile,hd])
    have hP : P.site (patchMap z b c φ x) = i.val := by
      by_contra hne
      exact hn (by simp [patchProfile,hne])
    refine ⟨hx hd,?_⟩
    have hl (i : Site) : latticePoint (r*M)⁻¹ i = r⁻¹ • latticePoint M⁻¹ i := by
      ext k
      simp [latticePoint,mul_assoc,mul_left_comm]
    rw [← hP,hl,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),mul_inv]
    exact mul_le_mul_of_nonneg_left (P.close _) (inv_nonneg.mpr hr.le)
  · simp only [boxArray,extendDirection,hi,↓reduceDIte,map_zero]
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    exact fun hn => False.elim (hn hx)

theorem patchProfile_bound (hr : 0 < r) (hf : doseFactor ν p Δ r M⁻¹ ≤ K)
    (hlo : 0 ≤ Δ) (hhi : Δ ≤ 1) (hreg : RegularStage W z b c φ)
    {x : Point 2} (hu : d x ≠ 0 → ‖x-z‖ ≤ W)
    (hd : |d x * r ^ (3/2-Δ)| ≤ 4) (i : Site) :
    |patchProfile ν p Δ P d z b c φ i x| ≤
      (8 * Real.sqrt K / r ^ (3/2 : ℝ)) / Real.sqrt (axialCorrelation ν ⌊r*M⌋₊) := by
  by_cases hd' : d x = 0
  · simp only [patchProfile,hd',zero_mul,mul_zero,abs_zero]
    positivity
  obtain ⟨hw,hw'⟩ := (hreg x (hu hd')).weight hlo hhi
  have ha : |amplitude r Δ d z b c 0 φ (r⁻¹ • x)| ≤ 8 := by
    rw [amplitude,smul_inv_smul₀ hr.ne',zero_add,abs_mul,abs_of_pos hw]
    exact (mul_le_mul hd hw' hw.le (by norm_num)).trans (by norm_num)
  have h := cellProfile_bound P (fun y => patchMap z b c φ (0 + r • y)) hr hf ha i
  rw [← patchProfile_scaled ν p Δ P d z b c 0 φ i hr _,smul_inv_smul₀ hr.ne',zero_add,
    abs_mul,abs_of_pos (Real.rpow_pos_of_pos hr _),mul_comm] at h
  rw [div_right_comm, le_div_iff₀ (Real.rpow_pos_of_pos hr _)]
  exact h

theorem patchProfile_cost (hr : 0 < r) (K : ℝ) :
    profileCost (2 * r) (8 * Real.sqrt K / r ^ (3/2 : ℝ)) = profileCost 2 (8 * Real.sqrt K) := by
  have hsq : (r ^ (3 / 2 : ℝ)) ^ 2 = r ^ 3 := by
    rw [← Real.rpow_mul_natCast hr.le,show (3/2:ℝ) * (↑(2:ℕ)) = (↑(3:ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  unfold profileCost
  rw [div_pow,hsq]
  field_simp

theorem RegularStage.localCells (hreg : RegularStage W z b c φ)
    (D : Finset Site) (hr : 0 < r) (hf : doseFactor ν p Δ r M⁻¹ ≤ K)
    (hlo : 0 ≤ Δ) (hhi : Δ ≤ 1)
    (hu : ∀ᵐ x ∂μ, d x ≠ 0 → ‖x-z‖ ≤ W)
    (hd : ∀ᵐ x ∂μ, ‖x-x₀‖ ≤ 64*w → |d x * r ^ (3/2-Δ)| ≤ 4)
    (hv : ∀ i : ↥S, ⇑(L (v i)) =ᵐ[μ] patchProfile ν p Δ P d z b c φ i.val) :
    LocalCells ν (r*M) (w/r) (2*r) (8 * Real.sqrt K / r ^ (3/2 : ℝ))
      x₀ {x | ‖x-z‖ ≤ W} (fun x => r⁻¹ • patchMap z b c φ x) L (boxArray D v) := by
  refine ⟨patchProfile_support D hr hu hv,?_,?_⟩
  · intro x hx y hy
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),← mul_assoc,
      mul_assoc 2 r,mul_inv_cancel₀ hr.ne',mul_one]
    exact hreg.lower hy hx
  · intro i
    by_cases hi : i.val ∈ S
    · simp only [boxArray,extendDirection,hi,↓reduceDIte]
      filter_upwards [hv ⟨i.val,hi⟩,hu,hd] with x he hx hdx
      rw [he,show 32 * (2*r) * (w/r) = 64*w by field_simp; ring]
      exact fun hnear => patchProfile_bound hr hf hlo hhi hreg hx (hdx hnear) i.val
    · simp only [boxArray,extendDirection,hi,↓reduceDIte,map_zero]
      filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
      rw [hx,Pi.zero_apply,abs_zero]
      intro _
      positivity

end UniqueCFT.Observation.Deformation
end
