module

public import UniqueCFT.Model.Cost
public import UniqueCFT.Entropy.Isolated.Series
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# One starting radius for all isolated-window scales

The exceptional set is removed once for the whole countable family
of quadrupled radii. The period length and the nonrandom overhead do
not enter that exceptional set.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter Set MeasureTheory Selection Selection.FiniteArm Real Entropy.Isolated
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology ENNReal

theorem ae_cap_radii {P : ℝ → Prop} (hP : ∀ᵐ R ∂volume.restrict (Ioi (0:ℝ)), P R) :
    ∀ᵐ R ∂volume.restrict (Ioi (0:ℝ)), ∀ n : ℕ, P (4^n * R) := by
  apply ae_exp_iff.mp
  refine ae_all_iff.mpr fun n => ?_
  have hh := (measurePreserving_add_left (volume : Measure ℝ) (log (4^n))).quasiMeasurePreserving.ae
    (ae_exp_iff.mpr hP)
  filter_upwards [hh] with s hs
  simpa only [exp_add,exp_log (show 0 < (4:ℝ)^n by positivity)] using hs

theorem exists_cap_radius {P : ℝ → Prop} {r s : ℝ} (hr : 0 < r) (hs : r < s)
    (hP : ∀ᵐ R ∂volume.restrict (Ioi (0:ℝ)), P R) :
    ∃ R ∈ Ioo r s, ∀ n : ℕ, P (4^n * R) := by
  have hu : Ioo r s ⊆ Ioi (0:ℝ) := fun _ hx => hr.trans hx.1
  have hn : (volume : Measure ℝ) (Ioo r s) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hs)).ne'
  have : NeZero ((volume : Measure ℝ).restrict (Ioo r s)) :=
    ⟨mt Measure.restrict_eq_zero.mp hn⟩
  exact ((ae_restrict_mem measurableSet_Ioo).and
    (ae_restrict_of_ae_restrict_of_subset hu (ae_cap_radii hP))).exists

variable {ν : CriticalState} {p : NormalizationTest} {α : ℝ}
    {t : ℕ → ℝ} {μ : FieldLaw} {y x : ℝ}

def radiusFee (ν : CriticalState) (t : ℕ → ℝ) (C R : ℝ) :=
  (envelopeCost ν t (log R) + C) / R

theorem radiusFee_nonneg {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R) :
    0 ≤ radiusFee ν t C R :=
  div_nonneg (add_nonneg ENNReal.toReal_nonneg hC) hR

theorem stepCost_radiusFee (ν : CriticalState) (t : ℕ → ℝ) (C L : ℝ) {R : ℝ}
    (hR : 0 < R) (n : ℕ) :
    stepCost R L (radiusFee ν t C) n =
      2*L/R * (radiusTerm (envelopeCost ν t) n (log R) + (1/2:ℝ)^n*C) := by
  have hpow : (1/2:ℝ)^n = (2:ℝ)^n / 4^n := by
    rw [← div_pow]
    norm_num
  rw [stepCost,radiusFee,radiusTerm,shifted,log_mul (by positivity) hR.ne',hpow]
  field_simp

theorem BalancedTangent.summable_cap_all (h : BalancedTangent ν p α t μ y x)
    (hα : 0 < α) (ha : α < 1/2) :
    ∀ᵐ R ∂volume.restrict (Ioi (0:ℝ)),
      (∀ n : ℕ, contactEnvelope ν t (log (4^n * R)) ≠ ⊤) ∧
      ∀ C L : ℝ, Summable (stepCost R L (radiusFee ν t C)) := by
  have hf := h.radii hα ha
  filter_upwards [ae_restrict_mem measurableSet_Ioi,hf,ae_cap_radii hf] with R hR hs he
  refine ⟨fun n => (he n).1,?_⟩
  intro C L
  have hg := summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (1/2:ℝ) < 1 by norm_num)
  exact ((hs.2.1.add (hg.mul_right C)).mul_left (2*L/R)).congr
    (fun n => (stepCost_radiusFee ν t C L hR n).symm)

theorem BalancedTangent.summable_cap (h : BalancedTangent ν p α t μ y x)
    (hα : 0 < α) (ha : α < 1/2) (C : ℝ) :
    ∀ᵐ R ∂volume.restrict (Ioi (0:ℝ)),
      (∀ n : ℕ, contactEnvelope ν t (log (4^n * R)) ≠ ⊤) ∧
      ∀ L : ℝ, Summable (stepCost R L (radiusFee ν t C)) :=
  (h.summable_cap_all hα ha).mono fun _ h => ⟨h.1,h.2 C⟩

end UniqueCFT
end
