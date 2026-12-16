module

public import UniqueCFT.Lattice.Report.Response.Block.Calibration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! For any sufficiently large fixed ratio the gains and the measured
second moments stay in compact subintervals of the positive reals,
uniformly in the fine width and the chosen kernel. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open Filter QFTModel.Ising3D Response
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {s n : ℕ}
    {r K B D : ℝ}

namespace Response.Block

theorem unit_upper (ν : CriticalState) (p : NormalizationTest) :
    ∃ B > 0, ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, 0 < s →
      unit ν p (s*n) ≤ B * arm ν (s*n) := by
  obtain ⟨B,hb,hu⟩ := normalization_bounds ν p
  have ht : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  obtain ⟨m,hm⟩ := eventually_atTop.mp (ht.eventually hu)
  refine ⟨B,hb,?_⟩
  filter_upwards [eventually_ge_atTop m] with n hn s hs
  have h := (hm (s*n) (hn.trans (Nat.le_mul_of_pos_left _ hs))).2
  rw [gain,one_div,inv_inv,Nat.floor_natCast] at h
  exact h

theorem arm_ratio (h : Axial ν K) (hk : 0 < K) (hs : 0 < s) (hn : 0 < n) :
    arm ν s ≤ Real.sqrt K * n * arm ν (s*n) := by
  have ha := arm_pos ν (s*n)
  apply le_of_sq_le_sq _ (by positivity)
  have h' := h s 1 n hs one_pos hn
  simp only [Nat.cast_one,one_pow,one_mul,mul_one] at h'
  rw [mul_pow,mul_pow,Real.sq_sqrt hk.le,mul_assoc]
  rw [← arm_sq ν s, ← arm_sq ν (s*n)] at h'

  exact h'

end Response.Block

theorem Allowed.reference_range (W : Allowed P s) (hn : 0 < n)
    (h : Block.Axial ν K) (hk : 0 < K) (hb : 0 < B) (hd : 0 < D)
    (hu : 0 < Block.unit ν p (s*n)) (h₁ : Block.unit ν p (s*n) ≤ B * arm ν (s*n))
    (h₂ : (arm ν (s*n))^2 ≤ D * (Block.unit ν p (s*n))^2) :
    1/(P.K * B) ≤ W.referenceGain n ∧
      W.referenceGain n ≤ Real.sqrt K * Real.sqrt D / P.menu.low * n := by
  let a := Block.coefficient ν P.L s (Block.reading W.copies P.menu.mark)
  have hc : P.menu.low ≤ a := W.reportAt.lower
  have hc' : a ≤ P.K := by
    unfold a
    rw [W.reading_eq]
    have hh := W.coefficient
    rw [Response.gain,one_div,inv_inv,Nat.floor_natCast] at hh
    exact hh.2
  have hp := P.menu.nonzero
  have ha := hp.trans_le hc
  have hK := P.magnetic.positive
  have hm : arm ν (s*n) ≤ arm ν s := arm_anti ν (Nat.le_mul_of_pos_right _ hn)
  have hs : arm ν (s*n) ≤ Real.sqrt D * Block.unit ν p (s*n) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hd.le]
    exact h₂
  change 1/(P.K * B) ≤ arm ν s / (a * Block.unit ν p (s*n)) ∧
    arm ν s / (a * Block.unit ν p (s*n)) ≤ _
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact (mul_le_mul hc' (h₁.trans (mul_le_mul_of_nonneg_left hm hb.le))
      hu.le hK.le).trans_eq (by ring)
  · rw [div_le_iff₀ (by positivity)]
    apply (Block.arm_ratio h hk W.pos hn).trans
    apply (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ Real.sqrt K * (n:ℝ))).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hu.le)
      (by positivity : 0 ≤ Real.sqrt K * Real.sqrt D / P.menu.low * (n:ℝ)))
    field_simp
    exact le_rfl

namespace Protocol

variable (P : Protocol ν p)

theorem reference_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, ∀ W : Allowed P s,
      c ≤ W.referenceGain n ∧ W.referenceGain n ≤ C * (n:ℝ) := by
  obtain ⟨K,hk,h⟩ := Block.exists_axial ν
  obtain ⟨B,hb,h₁⟩ := Block.unit_upper ν p
  obtain ⟨D,hd,h₂⟩ := Block.unit_bound ν p
  have hp := P.magnetic.positive
  have hs := P.menu.nonzero
  refine ⟨1/(P.K * B),Real.sqrt K * Real.sqrt D / P.menu.low,by positivity,by positivity,?_⟩
  filter_upwards [h₁,h₂,eventually_gt_atTop 0] with n hu hv hn s W
  exact W.reference_range hn h hk hb hd (hv s W.pos).1 (hu s W.pos) (hv s W.pos).2

theorem second_bounds (hr : r < 1/2) (hf : tsupport ⇑p.test ⊆ Metric.closedBall 0 r) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, ∀ W : Allowed P s,
      c/(n:ℝ)^2 ≤ W.second n ∧ W.second n ≤ C := by
  obtain ⟨c,C,hc,hC,h⟩ := P.reference_bounds
  refine ⟨(1/2)/C^2,2/c^2,by positivity,by positivity,?_⟩
  filter_upwards [h,P.second_concentration hr hf (by norm_num : (0:ℝ) < 1/2),
    eventually_gt_atTop 0] with n he ht hn s W
  obtain ⟨hl,hu⟩ := he s W
  obtain ⟨hp,hq⟩ := ht s W
  obtain ⟨h₁,h₂⟩ := abs_le.mp hq
  have hm := W.second_nonneg n
  constructor
  · rw [div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)]
    have hx := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hu 2) hm
    linarith only [h₁,hx]
  · rw [le_div_iff₀ (by positivity)]
    have hx := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le hl 2) hm
    linarith only [h₂,hx]

end Protocol
end UniqueCFT.Report
end
