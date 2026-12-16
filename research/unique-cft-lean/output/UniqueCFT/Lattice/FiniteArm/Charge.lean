module

public import UniqueCFT.Lattice.FiniteArm.Growth
public import UniqueCFT.Selection.Kernel.Budget
public import UniqueCFT.Selection.Kernel.RadiusSeries
public import UniqueCFT.Selection.FiniteArm.Annulus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The lattice payment for fixed positive lengths. Taking the lower
envelope before summing the scales avoids any interchange of an
infinite series with a liminf. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real Loop
open QFTModel.Ising3D
open scoped ENNReal

variable {ν : CriticalState} {t : ℕ → ℝ} {v α p γ B D C : ℝ}

def secantEnvelope (ν : CriticalState) (t : ℕ → ℝ) (v s : ℝ) : ℝ≥0∞ :=
  liminf (fun i => ENNReal.ofReal (latticeSecant ν v (t i + s))) atTop

theorem secantEnvelope_measurable (ν : CriticalState) (t : ℕ → ℝ) (hv : 0 < v) :
    Measurable (secantEnvelope ν t v) :=
  Measurable.liminf fun _ => ((latticeSecant.measurable ν hv.le).comp
    (measurable_const.add measurable_id)).ennreal_ofReal

theorem PolygonMean.envelope (h : PolygonMean ν α p γ B)
    (hα : 0 < α) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hb : ∀ i, baseReading ν α p (t i) ≤ D) (hv : 0 < v) (hu : v ≤ 1) :
    (∀ᵐ s, secantEnvelope ν t v s ≠ ⊤) ∧
    Budget α (B*(1+D)*v^(-γ)) (fun s => (secantEnvelope ν t v s).toReal) := by
  let f (i : ℕ) (s : ℝ) := ENNReal.ofReal (latticeSecant ν v (t i+s))
  have hm (i) : Measurable (f i) :=
    ((latticeSecant.measurable ν hv.le).comp
      (measurable_const.add measurable_id)).ennreal_ofReal
  have hi (i) : (∫⁻ s, f i s ∂timeMeasure α) ≤ ENNReal.ofReal (B*(1+D)*v^(-γ)) := by
    have he := (timeMeasure.integrable_iff hα _).mpr (latticeSecant.weighted ν hα hv (t i))
    have hp : 0 ≤ᵐ[timeMeasure α] (fun s => latticeSecant ν v (t i+s)) :=
      Eventually.of_forall fun _ => (latticeSecant.bounds ν hv _).1
    unfold f
    rw [← ofReal_integral_eq_lintegral_ofReal he hp,timeMeasure.smooth hα,mul_right_comm B]
    exact ENNReal.ofReal_le_ofReal ((h _ ⟨hv,hu⟩ _).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right (hb i) _) (by positivity)))
  have hx : (∫⁻ s, secantEnvelope ν t v s ∂timeMeasure α) ≤ ENNReal.ofReal (B*(1+D)*v^(-γ)) :=
    (lintegral_liminf_le hm).trans (liminf_le_of_frequently_le' (Frequently.of_forall hi))
  have hy := secantEnvelope_measurable ν t hv
  refine ⟨(timeMeasure.ae_iff hα).mp ((ae_lt_top hy
    (hx.trans_lt ENNReal.ofReal_lt_top).ne).mono fun _ hs => hs.ne), ?_⟩
  rw [timeMeasure.lintegral] at hx
  exact timeMeasure.budget hα (by positivity) hy hx

/-- Lattice upper payment at radius R using one dyadic relative length. -/
def windowFee (ν : CriticalState) (t : ℕ → ℝ) (C : ℝ) (j : ℕ) (R : ℝ) :=
  dyadic j * ((secantEnvelope ν t (dyadic j) (log R)).toReal + C)

theorem windowFee_nonneg (hC : 0 ≤ C) (j : ℕ) (R : ℝ) :
    0 ≤ windowFee ν t C j R :=
  mul_nonneg (dyadic_pos j).le (add_nonneg ENNReal.toReal_nonneg hC)

/-- The jth expansion doubles the length and quadruples the radius. -/
def windowTerm (ν : CriticalState) (t : ℕ → ℝ) (C : ℝ) (j : ℕ) (s : ℝ) :=
  windowFee ν t C j (4^j*exp s)

theorem PolygonMean.term (h : PolygonMean ν α p γ B)
    (hα : 0 < α) (hB : 0 ≤ B) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hb : ∀ i, baseReading ν α p (t i) ≤ D) (j : ℕ) :
    Budget α (annulusRatio α γ ^ j * (B*(1+D)) + tailRatio (2*α) ^ j * C)
      (windowTerm ν t C j) := by
  have hh := (h.envelope hα hB hD hb (dyadic_pos j) (dyadic_one j)).2
  have hc : MeanBound α (fun _ => C) C := by
    refine ⟨(kernel_integrable hα).mul_const C, ?_⟩
    rw [integral_mul_const,kernel_mass hα,one_mul]
  have hf := (hh.mean.add hc).budget hα (hh.measurable.add measurable_const)
    (fun _ => add_nonneg ENNReal.toReal_nonneg hC)
  have he : annulusRatio α γ ^ j * (B*(1+D)) + tailRatio (2*α) ^ j * C =
      tailRatio (2*α) ^ j * (B*(1+D)*dyadic j^(-γ)+C) := by
    rw [mul_add,← radiusWeight,annulusRatio,sub_eq_add_neg,Real.rpow_add (by norm_num),
      Real.rpow_one,shiftCost_large α (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4)),
      ← Real.rpow_natCast_mul (by norm_num), mul_comm (j:ℝ) α,
      Real.rpow_mul_natCast (by norm_num),dyadic,
      ← Real.rpow_natCast_mul (by norm_num), mul_comm (j:ℝ) (-γ),
      Real.rpow_mul_natCast (by norm_num),mul_pow,mul_pow]
    ring
  rw [he]
  convert hf.radius_term j using 1
  funext s
  rw [windowTerm,windowFee,log_mul (by positivity) (by positivity),log_exp]
  rfl

end UniqueCFT.Selection.FiniteArm
end
