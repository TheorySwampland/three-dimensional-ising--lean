module

public import UniqueCFT.Lattice.TwoPoint.Profile
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Decay of the magnetic determinant error

Compare the three inner scales by the sliding power bound while the
outer heat separation is held fixed. The small extra determinant
exponent pays for the finite derivative and logarithmic cutoff.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Magnetic

open Filter Real QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel}

theorem fixed_radial_scale (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) {q d : ℝ} (hq : 0 < q) (hd : 0 < d) :
    ∃ L : ℝ, 0 < L ∧ ∀ h : ℝ, 0 < h → radial K (q*h) ≤ L * radial K (d*h) := by
  rcases le_total q d with hqd | hqd
  · obtain ⟨β,C,_,_,hC,hb⟩ := TwoPoint.radial_power_lower ν
    have hx := Real.rpow_pos_of_pos (div_pos hq hd) β
    refine ⟨C / (q/d)^β,div_pos hC hx,?_⟩
    intro h hh
    have he := hb hμ hK (q*h) (d*h) (mul_pos hq hh) (mul_le_mul_of_nonneg_right hqd hh.le)
    rw [mul_div_mul_right _ _ hh.ne'] at he
    rw [div_mul_eq_mul_div, le_div_iff₀' hx]
    exact he
  refine ⟨1,zero_lt_one,?_⟩
  intro h hh
  rw [one_mul]
  exact TwoPoint.radial_antitone hμ hK (mul_pos hd hh) (mul_pos hq hh)
    (mul_le_mul_of_nonneg_right hqd hh.le)

theorem heat_scale_bound (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) {q : ℝ} (hq : 0 < q) :
    ∃ M : ℝ, 0 < M ∧ ∀ h : ℝ, 0 < h →
      √(radial K h) * √(radial K (q*h)) ≤ M * radial K (6*(q*h)) := by
  have hq' : 0 < 6*q := by positivity
  obtain ⟨A,hA,ha⟩ := fixed_radial_scale hμ hK zero_lt_one hq'
  obtain ⟨B,hB,hb⟩ := fixed_radial_scale hμ hK hq hq'
  refine ⟨√A * √B, by positivity, ?_⟩
  intro h hh
  have hl := ha h hh
  rw [one_mul] at hl
  have hk := radial_nonneg hμ hK (mul_pos hq' hh)
  rw [← mul_assoc (6:ℝ)]
  refine (mul_le_mul (Real.sqrt_le_sqrt hl) (Real.sqrt_le_sqrt (hb h hh))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [Real.sqrt_mul hA.le, Real.sqrt_mul hB.le, mul_mul_mul_comm, Real.mul_self_sqrt hk]

theorem power_log_limit {α : ℝ} (ha : 0 < α) :
    Tendsto (fun h : ℝ => h^α * (1 + |Real.log h|)) (𝓝[>] 0) (𝓝 0) := by
  have ht := (Real.continuousAt_rpow_const 0 α (.inr ha.le)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hu := ht.add (tendsto_log_mul_rpow_nhdsGT_zero ha).abs
  rw [Real.zero_rpow ha.ne', abs_zero, zero_add] at hu
  refine hu.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hh.le α), mul_add, mul_one, mul_comm |log h|]

private theorem heat_error_bound {h q d ζ ε C P L W b a x y z u v M : ℝ}
    (hh : 0 < h) (hq : 0 < q) (hd : 0 < d)
    (hx : 0 < x) (hz : 0 < z) (hu : 0 < u) (hv : 0 < v)
    (hb : 0 ≤ b ∧ b ≤ L * √x * h^(-ε) * (1 + |log h|))
    (ha : 0 ≤ a ∧ a ≤ W * √y) (hm : √x * √y ≤ M*z) :
    ‖C * (6*(q*h)/(7*d))^ζ * (u/z) * b * a * P / v‖ ≤
      (|C| * (6*q/(7*d))^ζ * u * |L| * |W| * M * |P| / v) *
        (h^(ζ-ε) * (1 + |log h|)) := by
  have hb' := hb.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self L) (Real.sqrt_nonneg x)) (by positivity))
    (by positivity))
  have ha' := ha.2.trans (mul_le_mul_of_nonneg_right (le_abs_self W) (Real.sqrt_nonneg _))
  have hba : b*a ≤ |L| * |W| * (M*z) * h^(-ε) * (1 + |log h|) := by
    refine (mul_le_mul hb' ha' ha.1 (by positivity)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ |L| * |W|)) (by positivity)) (by positivity))
    ring
  rw [Real.norm_eq_abs, mul_assoc _ b a]
  simp only [abs_div, abs_mul, abs_of_pos hz, abs_of_pos hu,
    abs_of_pos hv, abs_of_nonneg hb.1, abs_of_nonneg ha.1,
    abs_of_pos (Real.rpow_pos_of_pos (by positivity : 0 < 6*(q*h)/(7*d)) ζ)]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hba (by positivity)) (abs_nonneg _)) hv.le).trans_eq ?_
  rw [show 6*(q*h)/(7*d) = 6*q/(7*d)*h by ring, Real.mul_rpow (by positivity) hh.le,
    sub_eq_add_neg, Real.rpow_add hh]
  field_simp

theorem heat_error (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K)
    {q ζ ε d : ℝ} (hq : 0 < q) (hζ : ε < ζ) (hd : 0 < d) (C P : ℝ)
    {B A : ℝ → ℝ} {L W : ℝ}
    (hB : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 ≤ B h ∧
      B h ≤ L * Real.sqrt (radial K h) * h^(-ε) * (1 + |Real.log h|))
    (hA : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 ≤ A h ∧
      A h ≤ W * Real.sqrt (radial K (q*h))) :
    Tendsto (fun h => C * (6*(q*h)/(7*d))^ζ * (radial K (7*d) / radial K (6*(q*h))) *
      B h * A h * P / radial K 4) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M,_,hm⟩ := heat_scale_bound hμ hK hq
  have ht := (power_log_limit (sub_pos.mpr hζ)).const_mul
    (|C| * (6*q/(7*d))^ζ * radial K (7*d) * |L| * |W| * M * |P| / radial K 4)
  rw [mul_zero] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [hB, hA, self_mem_nhdsWithin] with h hb ha (hh : 0 < h)
  exact heat_error_bound hh hq hd (TwoPoint.radial_pos hμ hK hh)
    (TwoPoint.radial_pos hμ hK (by positivity))
    (TwoPoint.radial_pos hμ hK (by positivity)) (TwoPoint.radial_pos hμ hK (by norm_num))
    hb ha (hm h hh)

end UniqueCFT.Magnetic
end
