module

public import StressTensor.Contact.CoarseScale
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniformity of the compensated shell bound in the physical cell width.
Both residual terms are bounded before the near-shell sum. Only the
fixed exterior comparison needs their decay. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open Filter QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Unit (Cell Channel forecast_of_prediction)
open StressTensor.Mirror (forecast)
open StressTensor.Measurement (shear symmetricProbe)
open scoped Topology

variable {ν : CriticalState} {ℓ : ℝ × ℝ} {o : Origin ν}
    {ω δ τ θ h R : ℝ} {N : ℕ} {j : Channel}

def CoarseControlled (ν : CriticalState) (ω θ : ℝ) (A : Tensor) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ R in atTop,
    ControlledAt ν (coarse ν ω h A) θ B R

theorem coarse_controlled (g : CoarseMargin o ω δ τ θ N) (hb : PredictionBound ν ℓ)
    (hm : Affine.MassBound ν j.polarization) (hx : CoarseEstimate ν ℓ ω δ τ N j) :
    CoarseControlled ν ω θ j.polarization := by
  obtain ⟨D,hD,hd⟩ := coarse_mass g.width hm
  obtain ⟨C,hC,hc⟩ := hx
  have hj : ∀ i k, |j.polarization i k| ≤ 1 := by
    intro i k
    cases j <;> fin_cases i <;> fin_cases k <;>
      norm_num [Channel.polarization,shear,symmetricProbe,Matrix.single_apply]
  obtain ⟨A,hA,hf⟩ := forecast_of_prediction hb _ hj
  let E := 8^3 * (16:ℝ)^θ
  have hE : 0 < E := by unfold E; positivity
  refine ⟨1 + D * E + (C * (E + 2 * 4^3) + A * 4^3),by positivity,?_⟩
  filter_upwards [hd,hc,self_mem_nhdsWithin,mesh_zero.eventually_le_const zero_lt_one,
    (coarse_cutoff_large g.width).eventually (eventually_ge_atTop 1)] with h hd' hc' hh hu hM
  change 0 < h at hh
  filter_upwards [hd',hc',coarse_size_large hh,eventually_gt_atTop 0] with R hu' hx hs hR
  let s := (coarseSide h R:ℝ)
  let M := coarseCutoff ω h
  let P := coarse ν ω h j.polarization
  have hs' : 1 ≤ s := by unfold s; exact_mod_cast coarseSide_pos h R
  have hM' : 1 ≤ M := hM
  have hr : 1 ≤ P.radius R := one_le_mul_of_one_le_of_one_le hs' hM'
  have hh' := zero_lt_one.trans_le hr
  have hi := inv_pos.mpr hR
  have hθ := g.positive
  have hw := zero_lt_one.trans_le hs'
  have hcost : compensation θ R⁻¹ (8 * P.radius R) * s^(-3:ℝ) ≤ E :=
    coarse_compensation hθ g.cutoff hh hu hR hs
  have hpow : M^(3-(N:ℝ)) + s^(-τ) ≤ 2 := by
    have ht : (3:ℝ) < N := by exact_mod_cast g.tail
    rw [show (2:ℝ) = 1+1 by norm_num]
    exact add_le_add (Real.rpow_le_one_of_one_le_of_nonpos hM' (sub_nonpos.mpr ht.le))
      (Real.rpow_le_one_of_one_le_of_nonpos hs' (neg_nonpos.mpr g.rate.le))
  refine ⟨hr,fun t ht ha => ?_⟩
  have hq := compensation_pos hi ht θ
  have ht' := compensation_unit hi ht ha hθ.le
  constructor
  · intro ht8
    have hv := compensation_mono hi hθ.le ht.le ht8
    refine (mul_le_mul hv hu' (norm_nonneg _) (hq.le.trans hv)).trans ?_
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hcost hD).trans
      ((le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (by positivity)))
  intro ht4
  have ht4' := hr.trans ht4
  have hp4 := zero_lt_one.trans_le ht4'
  have hres := (compensation_far hi hh' ht4 g.gap).trans
    (compensation_mono (t := 8 * P.radius R) hi hθ.le (by positivity) (by linarith only [hh']))
  let Y := (-1 / j.amount ℓ) • forecast ν j.support (t/4)
  have hv : compensation θ R⁻¹ t * ‖P.exterior ν R (t/4) - Y‖ ≤ C * (E + 2 * 4^3) := by
    refine (mul_le_mul_of_nonneg_left (hx _ ht4) hq.le).trans ?_
    rw [mul_left_comm,mul_add,← mul_assoc,mul_left_comm (compensation θ R⁻¹ t)]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC
    · exact (mul_le_mul_of_nonneg_right hres (Real.rpow_nonneg hw.le _)).trans hcost
    exact mul_le_mul hpow ht' (by positivity) (by norm_num)
  have hf' : compensation θ R⁻¹ t * ‖Y‖ ≤ A * 4^3 := by
    unfold Y
    rw [← j.forecast_template]
    have he := (le_div_iff₀' (by positivity : 0 < (t/4)^3)).mpr (hf _ ht4')
    rw [div_eq_mul_inv A,← Real.rpow_ofNat (t/4) 3,← Real.rpow_neg hp4.le] at he
    refine (mul_le_mul_of_nonneg_left he hq.le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ht' hA
  refine (mul_le_mul_of_nonneg_left (norm_le_norm_sub_add _ Y) hq.le).trans ?_
  rw [mul_add]
  exact (add_le_add hv hf').trans (le_add_of_nonneg_left (by positivity))

end StressTensor.Contact
end
