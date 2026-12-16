module

public import UniqueCFT.Lattice.Report.Gauge.Forecast
public import UniqueCFT.Lattice.Report.ReverseTail
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Elementary bounds for positive finite evidence. All formulas
normalize in the true critical state; no lower bound on the probability
of the complete record is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Gauge

open QFTModel.Ising3D MeasureTheory Mixing
open scoped Classical

abbrev Reading := SpinConfiguration → ℝ

variable {ν : CriticalState} {X F G : Reading} {S T : Finset Site} {m C : ℝ}

structure Positive (S : Finset Site) (X : Reading) : Prop where
  support : SpinLocal S X
  pos : ∀ σ, 0 < X σ

namespace Positive

theorem const (S : Finset Site) (hm : 0 < m) : Positive S (fun _ => m) :=
  ⟨fun _ _ _ => rfl,fun _ => hm⟩

theorem mono (h : Positive S X) (ht : S ⊆ T) : Positive T X :=
  ⟨h.support.mono ht,h.pos⟩

theorem product (h : Positive S X) (hf : Positive T F) :
    Positive (S ∪ T) (fun σ => X σ * F σ) :=
  ⟨h.support.product hf.support,fun σ => mul_pos (h.pos σ) (hf.pos σ)⟩

theorem mass_pos (h : Positive S X) (ν : CriticalState) :
    0 < ∫ σ, X σ ∂ν.val.toMeasure := by
  have hu : Function.support X = Set.univ := Set.eq_univ_of_forall fun σ => (h.pos σ).ne'
  rw [integral_pos_iff_support_of_nonneg (fun σ => (h.pos σ).le)
    (h.support.integrable ν.val), hu, measure_univ]
  exact zero_lt_one

theorem mean_const (h : Positive S X) (ν : CriticalState) (c : ℝ) :
    weightedMean ν X (fun _ => c) = c := by
  rw [weightedMean, integral_mul_const, mul_div_cancel_left₀ _ (h.mass_pos ν).ne']

theorem mean_mono {U : Finset Site} (h : Positive S X) (ν : CriticalState)
    (hf : SpinLocal T F) (hg : SpinLocal U G) (he : ∀ σ, F σ ≤ G σ) :
    weightedMean ν X F ≤ weightedMean ν X G :=
  div_le_div_of_nonneg_right (integral_mono ((h.support.product hf).integrable ν.val)
    ((h.support.product hg).integrable ν.val)
    (fun σ => mul_le_mul_of_nonneg_left (he σ) (h.pos σ).le)) (h.mass_pos ν).le

theorem mean_le (h : Positive S X) (ν : CriticalState) (hf : SpinLocal T F)
    (he : ∀ σ, F σ ≤ C) : weightedMean ν X F ≤ C :=
  (h.mean_mono (U := T) ν hf (fun _ _ _ => rfl) he).trans_eq (h.mean_const ν C)

theorem le_mean (h : Positive S X) (ν : CriticalState) (hf : SpinLocal T F)
    (he : ∀ σ, C ≤ F σ) : C ≤ weightedMean ν X F :=
  (h.mean_const ν C).symm.trans_le (h.mean_mono (T := T) ν (fun _ _ _ => rfl) hf he)

theorem abs_mean (h : Positive S X) (ν : CriticalState) (hf : SpinLocal T F)
    (he : ∀ σ, |F σ| ≤ C) : |weightedMean ν X F| ≤ C :=
  abs_le.mpr ⟨h.le_mean ν hf (fun σ => (abs_le.mp (he σ)).1),
    h.mean_le ν hf (fun σ => (abs_le.mp (he σ)).2)⟩

theorem factor (h : Positive S X) (ν : CriticalState) (hf : Positive T F) (G : Reading) :
    weightedMean ν X (fun σ => F σ * G σ) =
      weightedMean ν X F * weightedMean ν (fun σ => X σ * F σ) G := by
  unfold weightedMean
  simp_rw [← mul_assoc]
  have hp := h.mass_pos ν
  have hq := (h.product hf).mass_pos ν
  field_simp

end Positive

theorem mean_sub {U : Finset Site} (ν : CriticalState) (hx : SpinLocal S X)
    (hf : SpinLocal T F) (hg : SpinLocal U G) :
    weightedMean ν X (fun σ => F σ - G σ) = weightedMean ν X F - weightedMean ν X G := by
  unfold weightedMean
  simp_rw [mul_sub]
  rw [integral_sub ((hx.product hf).integrable ν.val) ((hx.product hg).integrable ν.val),sub_div]

theorem mean_scale (ν : CriticalState) (X F : Reading) (c : ℝ) :
    weightedMean ν X (fun σ => c * F σ) = c * weightedMean ν X F := by
  unfold weightedMean
  simp_rw [mul_left_comm (X _) c, integral_const_mul, mul_div_assoc]

def cov (ν : CriticalState) (X F G : Reading) : ℝ :=
  weightedMean ν X (fun σ => F σ * G σ) - weightedMean ν X F * weightedMean ν X G

theorem cov_swap (ν : CriticalState) (X F G : Reading) : cov ν X F G = cov ν X G F := by
  unfold cov
  rw [mul_comm (weightedMean _ _ _)]
  exact congrArg (· - _) (congrArg (weightedMean ν X) (funext fun _ => mul_comm _ _))

theorem cov_factor (ν : CriticalState) (hx : Positive S X) (hf : Positive T F) (G : Reading) :
    cov ν X F G =
      weightedMean ν X F * (weightedMean ν (fun σ => X σ * F σ) G - weightedMean ν X G) := by
  rw [cov,hx.factor ν hf, mul_sub]

end UniqueCFT.Report.Gauge
end
