module

public import StressTensor.Ward.Remainder.Grid
public import StressTensor.Ward.DifferenceBound
public import StressTensor.Ward.Quadratic.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The radius at which magnetic probes are first removed shrinks to
zero in physical coordinates. The velocity order plus the mixing gain
need only be strictly greater than three. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward.Remainder

open Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open Contact (physicalBox coarseSide coarseSide_pos coarseSide_odd coarseCutoff
  coarse_cutoff_large coarse_radius_small coarse_size_large coarse_width_tendsto)
open Affine.Exchange (Gain)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {W : WightmanFamily 2}
    {μ : FieldLaw} {m n s b : ℕ} {f : Fin m → RealTest} {Δ e a R M p h K C : ℝ}
    {V : ℝ → Site → Variation}

private theorem first_radius (ha : 0 < a) (hh : 0 < h) (hM : 1 ≤ M)
    (hw : a*s ≤ 2*h) (hb : 2 ≤ b) (hu : 4*M*h ≤ 1/(b:ℝ)) :
    a*reach b s M ≤ 1 ∧ a*(s*M) ≤ 1 := by
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hp : 0 < (b:ℝ) := by linarith
  have hM' := zero_lt_one.trans_le hM
  have hu' := (le_div_iff₀ hp).mp hu
  have hu'' := hu.trans (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hb')
  constructor
  · refine (physical_reach ha hM' hw b).trans ?_
    refine le_trans ?_ hu'
    rw [show 4*M*h*b = (4*b)*(M*h) by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hw hM'.le).trans (by linarith [mul_pos hM' hh])

theorem vanish_of_order (h : IsMagneticCFTLimit ν z μ W Δ) (hf : IsCompactFamily f)
    (hR : 16 ≤ R) (g : Gain ν b K p) (he : 0 < e) (hu : e < 9/4)
    (hn : 3 < (n:ℝ)+e) (hC : 0 ≤ C)
    (hp : ∀ a : ℝ, 0 < a → ∀ o, e ≤ p ∨ (InversionOdd o (V a o) ∧ e ≤ p+1))
    (hr : Quadratic.Remote R V)
    (ho : ∀ a : ℝ, 0 < a → ∀ o, OrderBound n C a o (V a o))
    (hd : ∀ a : ℝ, 0 < a → ∀ o, Quadratic.SlopeBound n C a o (V a o))
    (ht : ∀ ω : ℝ, 0 < ω → ω < 1 → Tail ν R ω V) :
    Vanishes (grid ν z f R V) := by
  obtain ⟨ω,hω,hω',hη⟩ := choose_cutoff he hn
  obtain ⟨B,hB,hb⟩ := masks_all ν n hC
  obtain ⟨J,hJ,hj⟩ := removal h hf (show 1 ≤ R by linarith)
  refine vanishes_of_centers (by linarith) hJ.le (factor_nonneg hJ g.pos hB hu n b) hη ?_
  have hbp : 0 < (b:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : (0:ℕ)<2) g.factor
  filter_upwards [self_mem_nhdsWithin,hj,ht ω hω hω',
    (coarse_cutoff_large hω).eventually (eventually_ge_atTop 1),
    (coarse_radius_small hω').eventually_le_const (one_div_pos.mpr hbp)]
    with t ht' hrm htail hM hsmall
  change 0 < t at ht'
  filter_upwards [self_mem_nhdsWithin,hrm,htail,
    ((coarse_width_tendsto ht').comp tendsto_inv_nhdsGT_zero).eventually hb,
    tendsto_inv_nhdsGT_zero.eventually (coarse_size_large ht')] with a ha hv htail' hmask hsize
  change 0 < a at ha
  have hw := (width_bounds ha hsize).2
  obtain ⟨h₁,h₂⟩ := first_radius ha ht' hM hw g.factor hsmall
  intro o hmem
  have hm := hmask _ hM a ha (physicalBox R a) o _ (ho a ha o) (hd a ha o)
  exact (center hv g hJ ha hR (coarseSide_odd t a⁻¹) hM h₁ h₂ he hu hr
    (hp a ha o) hm (htail' o hmem)).trans (center_power hJ g.pos hB he hu ha ht' hw n b ω)

end StressTensor.Ward.Remainder
end
