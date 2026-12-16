module

public import UniqueCFT.Lattice.Report.Collar.Variation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Squared changes of local forecasts paid by a single endpoint bound.
The denominator is always the prediction on the initial pinned record. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Collar

open MeasureTheory Entropy Mixing
open Entropy.Transfer (pair triple)
open ConstructiveQFT.Model.Ising3D.ScalingLimit

variable (ν : ProbabilityMeasure SpinConfiguration) {X A B C : Finset Site}
  {K : ℝ}

/-- Every conditional atom at the later record is dominated relative to
the initial record, uniformly in the far pattern. -/
def Dominates (X C A : Finset Site) (K : ℝ) : Prop :=
  ∀ x : Pattern X, ∀ᵐ σ ∂ν.toMeasure, pred ν x A σ ≤ K * pred ν x C σ

/-- Relative second moment of the prediction on the current record. -/
def energy (X C A : Finset Site) : ℝ :=
  ∑ x : Pattern X, ∫ σ, pred ν x A σ ^ 2 / pred ν x C σ ∂ν.toMeasure

private lemma ratio_local (x : Pattern X) (hc : C ⊆ A) :
    SpinLocal A (fun σ => pred ν x A σ / pred ν x C σ) := by
  intro σ τ h
  simp only [(pred_local ν x A) σ τ h, (pred_local ν x C).mono hc σ τ h]

private lemma energy_int (x : Pattern X) (hc : C ⊆ A) :
    Integrable (fun σ => pred ν x A σ ^ 2 / pred ν x C σ) ν.toMeasure := by
  have hl : SpinLocal A (fun σ => pred ν x A σ ^ 2 / pred ν x C σ) := by
    intro σ τ h
    simp only [(pred_local ν x A) σ τ h, (pred_local ν x C).mono hc σ τ h]
  exact hl.integrable ν

lemma sum_pred_int (X A : Finset Site) :
    ∑ x : Pattern X, (∫ σ, pred ν x A σ ∂ν.toMeasure) = 1 := by
  rw [← integral_finsetSum Finset.univ (fun x _ => (pred_local ν x A).integrable ν)]
  refine (integral_congr_ae ?_).trans (show (∫ _ : SpinConfiguration, (1 : ℝ) ∂ν.toMeasure) = 1 by simp)
  filter_upwards [ae_record_pos ν A] with σ hs
  exact sum_cond ν X _ hs

@[simp] lemma energy_self (X A : Finset Site) : energy ν X A A = 1 := by
  have he (p : ℝ) : p ^ 2 / p = p := by
    by_cases h : p = 0
    · simp [h]
    field_simp
  simp_rw [energy, he, sum_pred_int]

lemma energy_upper (hc : C ⊆ A) (h : Dominates ν X C A K) :
    energy ν X C A ≤ K := by
  calc
    _ ≤ ∑ x : Pattern X, K * (∫ σ, pred ν x A σ ∂ν.toMeasure) := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← integral_const_mul]
      apply integral_mono_ae (energy_int ν x hc) (((pred_local ν x A).integrable ν).const_mul K)
      filter_upwards [h x] with σ hs
      change pred ν x A σ ^ 2 / pred ν x C σ ≤ K * pred ν x A σ
      have ha := pred_nonneg ν x A σ
      rcases (pred_nonneg ν x C σ).eq_or_lt with hz | hp
      · have ha' : pred ν x A σ = 0 := le_antisymm (by simpa [← hz] using hs) ha
        simp [ha']
      rw [div_le_iff₀ hp]
      nlinarith only [mul_le_mul_of_nonneg_left hs ha]
    _ = _ := by rw [← Finset.mul_sum, sum_pred_int, mul_one]

private lemma weighted_scalar {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h₁ : a ≤ K * c) (h₂ : b ≤ K * c) :
    (2 * d) * |b - a| ≤
      (b ^ 2 / c - a ^ 2 / c) - 2 * (b * (a / c) - a * (a / c)) + d ^ 2 * c := by
  rcases hc.eq_or_lt with hz | hp
  · subst c
    have ha' := le_antisymm (by simpa using h₁ : a ≤ 0) ha
    have hb' := le_antisymm (by simpa using h₂ : b ≤ 0) hb
    simp [ha', hb']
  have hh := div_nonneg (sq_nonneg (|b - a| - d * c)) hp.le
  have he : (b ^ 2 / c - a ^ 2 / c) - 2 * (b * (a / c) - a * (a / c)) +
      d ^ 2 * c - (2 * d) * |b - a| = (|b - a| - d * c) ^ 2 / c := by
    rw [sub_sq |b - a|, sq_abs]
    field_simp
    ring
  exact sub_nonneg.mp (he.symm ▸ hh)

private lemma single_charge (hc : C ⊆ A) (ha : A ⊆ B)
    (h₁ : Dominates ν X C A K) (h₂ : Dominates ν X C B K) (x : Pattern X) (d : ℝ) :
    (2 * d) * (∫ σ, |pred ν x B σ - pred ν x A σ| ∂ν.toMeasure) ≤
      (∫ σ, pred ν x B σ ^ 2 / pred ν x C σ ∂ν.toMeasure) -
        (∫ σ, pred ν x A σ ^ 2 / pred ν x C σ ∂ν.toMeasure) +
          d ^ 2 * (∫ σ, pred ν x C σ ∂ν.toMeasure) := by
  let f := fun σ => pred ν x A σ / pred ν x C σ
  have lf : SpinLocal A f := ratio_local ν x hc
  have ib := ((pred_local ν x B).mul (lf.mono ha)).integrable ν
  have ia := ((pred_local ν x A).mul lf).integrable ν
  have ig := (energy_int ν x (hc.trans ha)).sub (energy_int ν x hc)
  have ih := (ib.sub ia).const_mul 2
  have ii := ((pred_local ν x C).integrable ν).const_mul (d ^ 2)
  let g := fun σ => pred ν x B σ ^ 2 / pred ν x C σ - pred ν x A σ ^ 2 / pred ν x C σ
  let j := fun σ => pred ν x B σ * f σ - pred ν x A σ * f σ
  have hz : (∫ σ, 2 * j σ ∂ν.toMeasure) = 0 := by
    rw [integral_const_mul]
    unfold j
    rw [integral_sub ib ia, pred_pair ν x ha lf, sub_self, mul_zero]
  calc
    _ ≤ ∫ σ, g σ - 2 * j σ + d ^ 2 * pred ν x C σ ∂ν.toMeasure := by
      rw [← integral_const_mul]
      have hr := ((pred_local ν x B).sub ((pred_local ν x A).mono ha)).abs.integrable ν
      apply integral_mono_ae (hr.const_mul _) ((ig.sub ih).add ii)
      filter_upwards [h₁ x, h₂ x] with σ h₃ h₄
      exact weighted_scalar (pred_nonneg ν x A σ) (pred_nonneg ν x B σ)
        (pred_nonneg ν x C σ) h₃ h₄
    _ = _ := by
      have hg : Integrable g ν.toMeasure := ig
      have hh : Integrable (fun σ => 2 * j σ) ν.toMeasure := ih
      have hl : Integrable (fun σ => g σ - 2 * j σ) ν.toMeasure := hg.sub hh
      rw [integral_add hl ii, integral_sub hg hh, hz, sub_zero, integral_const_mul]
      exact congrArg (· + _) (integral_sub (energy_int ν x (hc.trans ha)) (energy_int ν x hc))

theorem charge (hc : C ⊆ A) (ha : A ⊆ B)
    (h₁ : Dominates ν X C A K) (h₂ : Dominates ν X C B K) :
    variationOf ν X A B ^ 2 ≤ energy ν X C B - energy ν X C A := by
  let d := variationOf ν X A B
  have hs := Finset.sum_le_sum (s := Finset.univ) fun x _ => single_charge ν hc ha h₁ h₂ x d
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sum_pred_int, mul_one] at hs
  change 2 * d * d ≤ energy ν X C B - energy ν X C A + d ^ 2 at hs
  change d ^ 2 ≤ _
  linarith only [hs]

end UniqueCFT.Report.Collar
end
