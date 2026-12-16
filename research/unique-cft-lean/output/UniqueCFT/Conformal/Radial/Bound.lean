module

public import UniqueCFT.Conformal.Radial.Space
public import UniqueCFT.Lattice.Reserve.Separated
import UniqueCFT.Analysis.HarmonicProfile
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

/-! Positive Euclidean radial separation gives a gap in the ambient
coordinate metric. The local-field comparison then applies directly,
including to the entire unbounded exterior. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open Coupling MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

private theorem radius_upper (x : Point 2) : radius x ≤ 2 * ‖x‖ := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  calc
    _ ≤ ∑ _i : Fin 3, ‖x‖^2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← sq_abs,← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) _
    _ ≤ _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      linarith only [sq_nonneg ‖x‖]

theorem radial_gap {r R : ℝ} {x y : Point 2} (hx : x ∈ inside r) (hy : y ∈ outside R) :
    (R-r)/2 ≤ dist x y := by
  have ht : radius y - radius x ≤ radius (y-x) := by
    have he (z : Point 2) : radius z = ‖WithLp.toLp 2 z‖ := by
      simp [radius, EuclideanSpace.norm_eq]
    rw [he,he,he,WithLp.toLp_sub]
    exact norm_sub_norm_le _ _
  rw [dist_comm,dist_eq_norm]
  linarith only [show radius x < r from hx,show R < radius y from hy,
    ht.trans (radius_upper (y-x))]

theorem separated_pair (hμ : IsSubsequentialScalingLimit ν p a μ)
    {r R : ℝ} (h : r < R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ A B : Set TemperedField, MeasurableSet[localField (inside r)] A →
      MeasurableSet[localField (outside R)] B →
      μ.toMeasure.real A * μ.toMeasure.real B ≤ C * μ.toMeasure.real (A ∩ B) ∧
      μ.toMeasure.real (A ∩ B) ≤ C * (μ.toMeasure.real A * μ.toMeasure.real B) :=
  exists_separated_events hμ
    (isBounded_iff_forall_norm_le.mpr ⟨r,fun x hx => (norm_le_euclidean_radius x).trans
      (show radius x < r from hx).le⟩)
    ⟨(R-r)/2,half_pos (sub_pos.mpr h),fun _ hx _ hy => radial_gap hx hy⟩

theorem separated (hμ : IsSubsequentialScalingLimit ν p a μ)
    {r : ℝ} (_hr : 0 < r) (h₁ : r < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ A B : Set TemperedField, MeasurableSet[localField (inside r)] A →
      MeasurableSet[localField (outside 1)] B →
      μ.toMeasure.real (A ∩ B) ≤ C * μ.toMeasure.real A * μ.toMeasure.real B := by
  obtain ⟨C,hC,hh⟩ := separated_pair hμ h₁
  exact ⟨C,zero_lt_one.trans_le hC,fun A B ha hb =>
    (hh A B ha hb).2.trans_eq (mul_assoc _ _ _).symm⟩

end UniqueCFT.Radial
end
