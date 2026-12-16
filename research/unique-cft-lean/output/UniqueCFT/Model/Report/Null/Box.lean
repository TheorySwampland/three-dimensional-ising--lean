module

public import UniqueCFT.Lattice.Report.Null.Field
public import UniqueCFT.Lattice.Report.Projection.Bound
public import UniqueCFT.Conformal.Radial.Ball
import UniqueCFT.Analysis.HarmonicProfile
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Each reported cube is read by the magnetic field inside a ball
of comparable radius. Conversely a fixed table outside the cube sees
only the exterior of the half-radius ball. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open MeasureTheory Lift Radial
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open scoped Classical

variable {A : Type} [Fintype A] {K : Kernel A} {R B : ℝ} {S : Finset Site}
    {f : (Site → A) → ℝ} {k : ℕ} {i : Site}

private theorem radius_le (x : Point 2) : radius x ≤ 2 * ‖x‖ := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  calc
    _ ≤ ∑ _i : Fin 3, ‖x‖^2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← sq_abs,← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x j) _
    _ ≤ _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      linarith only [sq_nonneg ‖x‖]

theorem report_inside (hr : R < 1/2) (hi : i ∈ box k) :
    Metric.ball (latticePoint 1 i) R ⊆ inside (10*((k:ℝ)+1)) := by
  intro x hx
  have h := norm_sub_norm_le x (latticePoint 1 i)
  rw [Annulus.physical_norm zero_lt_one,one_mul,←dist_eq_norm] at h
  have hk : (latticeRadius i : ℝ) ≤ k := Nat.cast_le.mpr (mem_box_iff_latticeRadius_le.mp hi)
  exact (radius_le x).trans_lt (by
    linarith only [h,hk,Metric.mem_ball.mp hx,hr,Nat.cast_nonneg (α := ℝ) k])

theorem report_outside (hr : R < 1/2) (hk : 0 < k) (hi : i ∉ box k) :
    Metric.ball (latticePoint 1 i) R ⊆ outsideAt 0 ((k:ℝ)/2) := by
  intro x hx
  have h : (k:ℝ) < latticeRadius i :=
    Nat.cast_lt.mpr (lt_of_not_ge fun h => hi (mem_box_iff_latticeRadius_le.mpr h))
  have hn := norm_sub_norm_le (latticePoint 1 i) x
  rw [Annulus.physical_norm zero_lt_one,one_mul,←dist_eq_norm,dist_comm] at hn
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  rw [outsideAt_zero]
  exact lt_of_lt_of_le (by linarith only [h,hn,hr,Metric.mem_ball.mp hx,hk'])
    (norm_le_euclidean_radius x)

theorem readField_box (μ : FieldLaw) (hL : Local K R) (hr : R < 1/2)
    (a : A) (k : ℕ) (f : (Site → A) → ℝ) :
    readField μ hL a (box k) f ∈ localSpace μ (inside (10*((k:ℝ)+1))) := by
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr
    ((reading_local hL a f (fun _ hi => report_inside hr hi)).stronglyMeasurable.aestronglyMeasurable.congr (readField_ae μ hL a _ _).symm)

theorem readField_bound (μ : FieldLaw) (hL : Local K R) (a : A) (S : Finset Site)
    (hb : ∀ x, |f x| ≤ B) :
    ∀ᵐ X ∂μ.toMeasure, |readField μ hL a S f X| ≤ B := by
  filter_upwards [readField_ae μ hL a S f] with X hX
  rw [hX]
  exact reading_bound K a S hb X

theorem readField_norm (μ : FieldLaw) (hL : Local K R) (a : A) (S : Finset Site)
    (hb : ∀ x, |f x| ≤ B) : ‖readField μ hL a S f‖ ≤ B := by
  have hp := (abs_nonneg _).trans (hb (fun _ => a))
  have hh : ∀ᵐ X ∂μ.toMeasure, ‖readField μ hL a S f X‖ ≤ B := by
    simpa only [Real.norm_eq_abs] using readField_bound μ hL a S hb
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound hp hh

theorem readField_summable (μ : FieldLaw) (hL : Local K R) (a : A)
    {f : ℕ → (Site → A) → ℝ} {b : ℕ → ℝ}
    (hb : ∀ j x, |f j x| ≤ b j)
    (hs : ∀ p : ℕ, Summable (fun j : ℕ => (1+(j:ℝ))^p * b j)) (N : ℕ) :
    Summable (fun j : ℕ => (1+(j:ℝ))^N * ‖readField μ hL a (box j) (f j)‖) :=
  Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun j => mul_le_mul_of_nonneg_left (readField_norm μ hL a _ (hb j)) (by positivity)) (hs N)

end UniqueCFT.Report.Null
end
