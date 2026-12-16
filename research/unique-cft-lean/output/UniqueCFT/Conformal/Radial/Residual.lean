module

public import UniqueCFT.Conformal.Radial.High
public import UniqueCFT.Conformal.Radial.Low
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Residual after subtracting the low modes from each packet.
It tends to zero for fixed packet index and has a uniform bound
that can be summed before sending the cutoff to infinity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial.LocalFunctional.Averages

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Filter
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ r ρ : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hs : IsScaleCovariant μ Δ}
    {h : LocalFunctional μ F ρ}

def residual {M : LowModes hs} (A : h.Averages hμ M r) (N m : ℕ) (w : Space μ) :=
  (if m < Nat.sqrt N then h.packet hμ hs N m w else 0) - A.volume N m w

variable (hcf : IsConformalField μ Δ) {M : LowModes hcf.1} (A : h.Averages hμ M r)
    {T : Ambient μ →L[ℝ] F}
    (hT : ∀ x ∈ localSpace μ (inside (r+2)), h.value x = T x)
    (hr : 0 < r) (hr' : r ≤ ρ)

include hT hr hr'

theorem estimate {N m : ℕ} (hN : 0 < N) (hm : m < Nat.sqrt N)
    (hs' : packetRadius m / N ≤ r) (w : Space μ) :
    ‖A.residual N m w‖ ≤
      ‖T‖ * (r⁻¹)^3 * (packetRadius m)^3 * ‖w‖ * ((packetRadius m/N)/r)^M.gap +
        A.cost * (packetRadius m)^3 * ‖w‖ / (N:ℝ) := by
  rw [residual,ite_eq_left hm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (h.high_grid hμ hcf M hT hr hr' hN hs' w) (A.low hN m w))

theorem vanishes (m : ℕ) (w : Space μ) :
    Tendsto (fun N : ℕ => A.residual N m w) atTop (𝓝 0) := by
  have ht : Tendsto (fun N : ℕ => (packetRadius m/N)/r) atTop (𝓝 0) := by
    simpa only [zero_div] using
      ((tendsto_const_nhds (x := packetRadius m)).div_atTop tendsto_natCast_atTop_atTop).div_const r
  have hv := (ht.rpow_const_nhds_zero M.positive).const_mul
    (‖T‖ * (r⁻¹)^3 * (packetRadius m)^3 * ‖w‖)
  have hu := (tendsto_const_nhds (x := A.cost * (packetRadius m)^3 * ‖w‖)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have he := hv.add hu
  rw [mul_zero,add_zero] at he
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [eventually_gt_atTop (0:ℕ),packet_included m,packet_small hr] with N hN hm hs'
  exact A.estimate hcf hT hr hr' hN hm (hs' m hm) w

theorem dominates :
    ∀ᶠ N : ℕ in atTop, ∀ (m : ℕ) (w : Space μ),
      ‖A.residual N m w‖ ≤ (‖T‖ * (r⁻¹)^3 + A.cost) * ((packetRadius m)^8 * ‖w‖) := by
  filter_upwards [eventually_gt_atTop (0:ℕ),packet_small hr] with N hN hs'
  intro m w
  have hp := packetRadius_pos m
  have ha := A.cost_nonneg
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  rw [add_mul]
  by_cases hm : m < Nat.sqrt N
  · have hs := hs' m hm
    have hq : ((packetRadius m/N)/r)^M.gap ≤ 1 :=
      Real.rpow_le_one (by positivity) ((div_le_one hr).mpr hs) M.positive.le
    refine (A.estimate hcf hT hr hr' hN hm hs w).trans (add_le_add ?_ ?_)
    · apply (mul_le_of_le_one_right (by positivity) hq).trans
      rw [mul_assoc _ _ ‖w‖]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (packet_cube m)
        (norm_nonneg _)) (by positivity)
    · apply (div_le_self (by positivity) hn).trans
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (packet_cube m)
        (norm_nonneg _)) ha
  · rw [residual,ite_eq_right hm,zero_sub,norm_neg]
    refine (A.omitted hN (le_of_not_gt hm) w).trans ?_
    rw [mul_assoc]
    exact le_add_of_nonneg_left (by positivity)

end UniqueCFT.Radial.LocalFunctional.Averages
end
