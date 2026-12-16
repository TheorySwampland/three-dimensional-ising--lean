module

public import UniqueCFT.Lattice.FiniteArm.Cap
public import UniqueCFT.Model.IsolatedRate
public import UniqueCFT.Entropy.Isolated.LatticeFinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Lattice deletion with a fixed positive relative length. Each short
arm is charged once, irrespective of the derivative at zero. Longer arms
use the decreasing secant of the same lattice excess. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set Real Entropy Entropy.Sweep Entropy.FiniteArm
open QFTModel.Ising3D
open scoped ENNReal

variable {ν : CriticalState} {t : ℕ → ℝ} {R L C v x y e z : ℝ}

private theorem excess_increasing (ν : CriticalState) (r : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    excess (planeEntropy ν) r x ≤ excess (planeEntropy ν) r y := by
  have h := planeStripEntropy ν
  have hu := sub_nonneg.mpr hxy
  have he := contact_le_excess h.submod h.translate h.nonneg r hu hx
  rw [contact_eq_defect h.translate r hu hx,sub_add_cancel] at he
  linarith only [he]

theorem excess_at_secant (ν : CriticalState) (u : ℝ)
    (hR : 0 < R) (hL : 0 < L) (hv : 0 < v) :
    excess (planeEntropy ν) (exp u * R) (exp u * L) ≤
      (1+L/(v*R)) * (v*latticeSecant ν v (u+log R)) := by
  have h := planeStripEntropy ν
  have hh := mul_pos (exp_pos u) hL
  have ht := mul_pos hv (mul_pos (exp_pos u) hR)
  have he := excess_nonneg h.submod h.translate h.nonneg (exp u*R) ht.le
  rw [latticeSecant,mul_div_cancel₀ _ hv.ne',exp_add,exp_log hR,add_mul,one_mul]
  rcases le_total (exp u * L) (v*(exp u*R)) with hle | hle
  · exact (excess_increasing ν _ hh.le hle).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) he))
  · refine le_add_of_nonneg_of_le he ?_
    have hb := secant_antitone (excess_concave h.submod h.translate h.nonneg (exp u*R))
      (excess_zero _ _).ge ht hh hle
    rw [div_le_div_iff₀ hh ht] at hb
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact le_of_mul_le_mul_left (by linarith only [hb]) (exp_pos u)

theorem rate_at_secant (hc : Isolated.StripConstant ν C) (ht : Tendsto t atTop atTop)
    (hL : 0 < L) (he : 0 < e) (hr : e < R) (j : ℕ)
    (hf : secantEnvelope ν t (dyadic j) (log R) ≠ ⊤)
    (hz : ∀ᶠ n in atTop, z < excess (planeEntropy ν) (exp (t n)*R) (exp (t n)*L) +
      (exp (t n)*L)*stripGap (planeEntropy ν) (2*(exp (t n)*R)-exp (t n)*e)) :
    z ≤ (1+L/(dyadic j*R)) * windowFee ν t C j R := by
  have hR := he.trans hr
  have hv := dyadic_pos j
  let A := 1+L/(dyadic j*R)
  have ha : 0 < A := by unfold A; positivity
  have h : ENNReal.ofReal (z/(A*dyadic j) - C) ≤ secantEnvelope ν t (dyadic j) (log R) := by
    unfold secantEnvelope
    refine le_liminf_of_le (h := ?_)
    filter_upwards [hz,hc.2 (tendsto_exp_atTop.comp ht) he hr] with n hn hs
    apply ENNReal.ofReal_le_ofReal
    rw [sub_le_iff_le_add,div_le_iff₀ (mul_pos ha hv)]
    have hh := excess_at_secant ν (t n) hR hL hv
    have hc' := hc.1
    have he' : L * (C/R) ≤ A * (dyadic j*C) := by
      unfold A
      rw [add_mul,one_mul,show L/(dyadic j*R)*(dyadic j*C) = L*(C/R) by field_simp]
      exact le_add_of_nonneg_left (mul_nonneg hv.le hc')
    have hu := (mul_le_mul_of_nonneg_left hs hL.le).trans he'
    simp only [Function.comp_apply] at hu
    change _ ≤ A * _ at hh
    linarith only [hn,hu,hh]
  have h' := (ENNReal.ofReal_le_iff_le_toReal hf).mp h
  rw [sub_le_iff_le_add,div_le_iff₀ (mul_pos ha hv),mul_comm _ (A*dyadic j),mul_assoc A] at h'
  exact h'

end UniqueCFT.Selection.FiniteArm
end
