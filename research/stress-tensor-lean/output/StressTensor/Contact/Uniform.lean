module

public import StressTensor.Contact.Compensation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform cell and projection norms sufficient for removal of the
near magnetic legs. The inner bound uses the original cell, not a
prediction at a shell that might intersect its support. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open Filter QFTModel.Ising3D StressTensor.Unit
open StressTensor.Measurement (shear symmetricProbe)
open StressTensor.Mirror (forecast)

variable {ν : CriticalState} {ℓ : ℝ × ℝ} {P : Cell} {l ω δ τ θ B : ℝ} {j : Channel}

/-- A power loss is allowed down to the exact cell radius. -/
def ControlledAt (ν : CriticalState) (P : Cell) (θ B S : ℝ) : Prop :=
  1 ≤ P.radius S ∧ ∀ t : ℝ, 0 < t → S⁻¹ * t ≤ 1 →
    (t ≤ 8 * P.radius S →
      compensation θ S⁻¹ t * ‖Mirror.reading ν (P.support S)‖ ≤ B) ∧
    (P.radius S ≤ t / 4 →
      compensation θ S⁻¹ t * ‖P.exterior ν S (t/4)‖ ≤ B)

def Controlled (ν : CriticalState) (P : Cell) (θ : ℝ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ S in atTop, ControlledAt ν P θ B S

theorem controlled (hr : Regime l ω δ τ) (hp : P.Size ν l ω)
    (hb : PredictionBound ν ℓ) (hx : Shrinking ν P j (j.amount ℓ) l δ τ)
    (hθ : 0 < θ) (hd : θ ≤ δ) (hω : ω * (3 + θ) ≤ θ) :
    Controlled ν P θ := by
  obtain ⟨D,hD,hs⟩ := hp.support_bound
  obtain ⟨N,hN,hn⟩ := hp.norm_bound
  obtain ⟨C,hC,hc⟩ := hx
  have hj : ∀ i k, |j.polarization i k| ≤ 1 := by
    intro i k
    cases j <;> fin_cases i <;> fin_cases k <;>
      norm_num [Channel.polarization,shear,symmetricProbe,Matrix.single_apply]
  obtain ⟨A,hA,hf⟩ := forecast_of_prediction hb _ hj
  let E := shellCost D ω θ
  have hE : 0 < E := by unfold E shellCost; positivity
  refine ⟨1 + N * E + (C * (E + 4^3) + A * 4^3),by positivity,?_⟩
  filter_upwards [hs,hn,hc,eventually_ge_atTop 1] with S hs' hn' hc' hS
  have hS' := zero_lt_one.trans_le hS
  have hi := inv_pos.mpr hS'
  have hw := width_pos l S
  have hh := zero_lt_one.trans_le hs'.1
  have hh' := compensation_width hS hr.width_pos hr.width_lt_one hD hh hs'.2 hθ hω
  refine ⟨hs'.1,fun t ht hu => ?_⟩
  have hq := compensation_pos hi ht θ
  have ht' := compensation_unit hi ht hu hθ.le
  constructor
  · intro hx
    have hv := compensation_mono hi hθ.le ht.le hx
    refine (mul_le_mul hv hn' (norm_nonneg _) (hq.le.trans hv)).trans ?_
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hh' hN).trans
      ((le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (by positivity)))
  intro hx
  have ht4 := hs'.1.trans hx
  have hp4 := zero_lt_one.trans_le ht4
  have hres := (compensation_far hi hh hx hd).trans
    (compensation_mono (t := 8 * P.radius S) hi hθ.le (by positivity) (by linarith only [hh]))
  have hpow : S^(-τ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hS (neg_nonpos.mpr hr.power.le)
  have hv : compensation θ S⁻¹ t * ‖P.exterior ν S (t/4) -
      (-1 / j.amount ℓ) • forecast ν j.support (t/4)‖ ≤ C * (E + 4^3) := by
    refine (mul_le_mul_of_nonneg_left (hc' _ hx) hq.le).trans ?_
    rw [mul_left_comm,mul_add,← mul_assoc,← mul_assoc _ (S^(-τ))]
    exact mul_le_mul_of_nonneg_left (add_le_add
      ((mul_le_mul_of_nonneg_right hres (by positivity)).trans hh')
      ((mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hq.le hpow)
        (by positivity)).trans ht')) hC
  have hf' : compensation θ S⁻¹ t *
      ‖(-1 / j.amount ℓ) • forecast ν j.support (t/4)‖ ≤ A * 4^3 := by
    rw [← j.forecast_template]
    have he := (le_div_iff₀' (by positivity : 0 < (t/4)^3)).mpr (hf _ ht4)
    rw [div_eq_mul_inv A,← Real.rpow_ofNat (t/4) 3,← Real.rpow_neg hp4.le] at he
    refine (mul_le_mul_of_nonneg_left he hq.le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ht' hA
  refine (mul_le_mul_of_nonneg_left (norm_le_norm_sub_add _ ((-1 / j.amount ℓ) • forecast ν j.support (t/4))) hq.le).trans ?_
  rw [mul_add]
  exact (add_le_add hv hf').trans (le_add_of_nonneg_left (by positivity))

end StressTensor.Contact
end
