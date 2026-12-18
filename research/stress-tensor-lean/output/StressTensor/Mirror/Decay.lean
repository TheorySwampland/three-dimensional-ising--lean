module

public import StressTensor.Mirror.Shell
public import StressTensor.Contact.Prediction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A dual formulation of the cubic decay estimate. The first two
records are the one-ring box. Larger records are the actual spin
shells. Thus a bound against these tests also controls every microscopic
cutoff appearing in a contact estimate. -/

@[expose] public section
noncomputable section
namespace StressTensor.Mirror

open Filter MeasureTheory QFTModel.Ising3D
open UniqueCFT.Mixing
open UniqueCFT.Transfer (shell mem_shell)
open UniqueCFT.Report.Spatial (Cube)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open StressTensor.Contact
open scoped RealInnerProductSpace

def record (s : ℕ) : Finset Site := if s ≤ 1 then box 1 else shell 0 s

def rms (ν : CriticalState) (H : SpinConfiguration → ℝ) : ℝ :=
  Real.sqrt (∫ σ, H σ ^ 2 ∂ν.val.toMeasure)

/-- All tests against the outside record, in the original infinite-volume law. -/
structure Cost (ν : CriticalState) (F : SpinConfiguration → ℝ) (C : ℝ) : Prop where
  localF : SpinLocal (box 1) F
  upper : ∀ (s : ℕ) (H : SpinConfiguration → ℝ), SpinLocal (record s) H →
    |∫ σ, F σ * H σ ∂ν.val.toMeasure| ≤ C * (rms ν H / (max 1 (s : ℝ)) ^ 3)

def CubicDecay (ν : CriticalState) (F : SpinConfiguration → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ Cost ν F C

variable {ν : CriticalState} {F G H : SpinConfiguration → ℝ} {C D : ℝ}
    {S : Finset Site}

theorem rms_sq (ν : CriticalState) (H : SpinConfiguration → ℝ) :
    rms ν H ^ 2 = ∫ σ, H σ ^ 2 ∂ν.val.toMeasure :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

theorem rms_reading (ν : CriticalState) (hH : SpinLocal S H) :
    rms ν H = ‖reading ν hH‖ := by
  rw [rms, ← reading_norm_sq ν hH, Real.sqrt_sq (norm_nonneg _)]

private theorem dual_bound {u : Ambient ν} (hH : SpinLocal S H) :
    |∫ σ, u σ * H σ ∂ν.val.toMeasure| ≤ ‖u‖ * rms ν H := by
  have he : ⟪u, reading ν hH⟫ = ∫ σ, u σ * H σ ∂ν.val.toMeasure := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [reading_ae ν hH] with σ hh
    rw [hh, Real.inner_apply]
  rw [← he, rms_reading ν hH]
  exact abs_real_inner_le_norm _ _

/-- Boundedness of t³ times the norm of the one-ring forecast for large
real radii suffices. The cap and all smaller radii are then automatic. -/
theorem cubic_decay_of_Q (hF : SpinLocal (box 1) F)
    (hQ : ∀ᶠ t : ℝ in atTop, t ^ 3 * ‖Q ν t (reading ν hF)‖ ≤ C) : CubicDecay ν F := by
  obtain ⟨R, hr⟩ := eventually_atTop.1 hQ
  let h := reading ν hF
  let L := max R 1
  have hl : 1 ≤ L := le_max_right _ _
  let K := (L+1)^3 * ‖h‖ + 8 * |C| + 1
  have hp : 0 ≤ (L+1)^3 * ‖h‖ := mul_nonneg (pow_nonneg (by linarith) _) (norm_nonneg _)
  have hk : 0 < K := by dsimp only [K]; linarith [abs_nonneg C]
  have hk₀ : (L+1)^3 * ‖h‖ ≤ K := by dsimp only [K]; linarith [abs_nonneg C]
  have hk₁ : 8 * C ≤ K := by dsimp only [K]; linarith [le_abs_self C]
  have hk₂ : ‖h‖ ≤ K := (le_mul_of_one_le_left (norm_nonneg _)
    (one_le_pow₀ (by linarith : 1 ≤ L + 1) (n := 3))).trans hk₀
  have hb (t : ℝ) (ht : 1 ≤ t) : ‖Q ν t h‖ ≤ K / (t+1)^3 := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    rcases le_total L t with hlt | htl
    · have hm : (t+1)^3 ≤ 8 * t^3 := by
        calc
          _ ≤ (2*t)^3 := pow_le_pow_left₀ (by positivity) (by linarith) _
          _ = _ := by ring
      exact (mul_le_mul_of_nonneg_right hm (norm_nonneg _)).trans (by
        rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left (hr t ((le_max_left R 1).trans hlt))
          (by norm_num : (0:ℝ) ≤ 8)).trans hk₁)
    exact (mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add_left htl 1) 3)
      (Q_norm_le _ _) (norm_nonneg _) (pow_nonneg (by linarith) _)).trans hk₀
  refine ⟨K, hk, hF, fun s H hH => ?_⟩
  by_cases hs : s ≤ 1
  · have he : (∫ σ, F σ * H σ ∂ν.val.toMeasure) =
        ∫ σ, h σ * H σ ∂ν.val.toMeasure := by
      apply integral_congr_ae
      filter_upwards [reading_ae ν hF] with σ hh
      rw [← hh]
    rw [he, max_eq_left (by exact_mod_cast hs : (s : ℝ) ≤ 1), one_pow, div_one]
    exact (dual_bound hH).trans (mul_le_mul_of_nonneg_right hk₂ (Real.sqrt_nonneg _))
  have hu : 1 < (s : ℝ) := by exact_mod_cast (lt_of_not_ge hs)
  let t := (s : ℝ) - 1
  have ht : 1 ≤ t := by
    have : (2 : ℝ) ≤ s := by exact_mod_cast (show 2 ≤ s by omega)
    dsimp only [t]
    linarith
  have ht' : t + 1 = s := sub_add_cancel _ _
  have hfloor : ⌊t⌋₊ + 1 = s := by
    rw [← Nat.floor_add_one (by linarith : 0 ≤ t), ht', Nat.floor_natCast]
  have hi : Inside t (box 1) := by
    intro i hmem
    have hi := mem_box_iff_latticeRadius_le.mp hmem
    omega
  have ho : ∀ j ∈ record s, ⌊t⌋₊ < latticeRadius j := by
    intro j hj
    rw [record, ite_eq_right hs, mem_shell, sub_zero] at hj
    omega
  rw [← Q_pair ν hF hH hi ho, max_eq_right hu.le]
  refine (dual_bound hH).trans ?_
  have hsize := hb t ht
  rw [ht'] at hsize
  exact (mul_le_mul_of_nonneg_right hsize (Real.sqrt_nonneg _ : 0 ≤ rms ν H)).trans_eq
    (by simp only [rms]; ring)

end StressTensor.Mirror
end
