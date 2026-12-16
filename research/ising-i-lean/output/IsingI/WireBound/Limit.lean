module

public import IsingI.WireBound.Estimate
public import IsingI.WireBound.Separator
public import IsingI.Wired.Basic
import IsingI.Interior

/-! Uniform endpoint bounds for all finite nonnegative wire strengths. -/

@[expose] public section
noncomputable section
namespace IsingI.WireBound

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid BoxHit

/-- At the scale of a good shell, the location of all holes outside the
two complete buffers is immaterial. The same constant works for one or
two wires and does not depend on their strength. -/
theorem leg_of_shell {ν : CriticalState} {k L J r : ℕ} {c H t : ℝ}
    (hr : 0 < r) (hk : 1 ≤ k) (hc : 0 < c) (hH : 1 ≤ H)
    (hi : InteriorLower ν L c) (hh : Harnack.Comparison J H)
    (ht : 0 ≤ t) (hshell : GoodShell ν (mag t) r k (threshold c)) :
    let C := max (cost k H c) (cost k H c ^ 2)
    SingleLeg ν (mag t) r (buffer L J k) C ∧ DoubleLeg ν (wire t) r (buffer L J k) C := by
  have hs := single_of_shell hr hc hH hi hh hshell
    (fun T o i => mag_nonneg ht T o r i) (single_step ht r)
  have hd := double_of_shell hr hk hc hH hi hh hshell hs
    (fun T o p => wire_range ht T o p r) (double_step ht r)
  constructor
  · intro T o hbuf y hy hfar
    exact (hs T o hbuf y hy hfar).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)) (G_nonneg _ _ _))
  · intro T o p hbuf hbuf' hfar
    exact (hd T o p hbuf hbuf' hfar).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_right _ _) (density_pos ν hr).le) (G_nonneg _ _ _))

/-- Pick the small shell threshold after the interior constant, then
choose the buffer and endpoint constants before specifying any box. -/
theorem exists_leg_of_inputs (ν : CriticalState) (K : ℝ)
    (hh : ∃ (J : ℕ) (H : ℝ), 6 ≤ J ∧ 1 ≤ H ∧ Harnack.Comparison J H)
    (hs : ∀ ε : ℝ, 0 < ε →
      ∃ k R : ℕ, 1 ≤ k ∧ ∀ r ≥ R, wiredArm r ≤ K * Real.sqrt (density ν r) →
        ∀ t : ℝ, 0 ≤ t → GoodShell ν (mag t) r k ε) :
    ∃ (b R : ℕ) (C : ℝ), 1 ≤ b ∧ 0 < C ∧
      ∀ r ≥ R, wiredArm r ≤ K * Real.sqrt (density ν r) →
        ∀ t : ℝ, 0 ≤ t → SingleLeg ν (mag t) r b C ∧ DoubleLeg ν (wire t) r b C := by
  obtain ⟨L, c, _, hc, hi⟩ := interior_lower ν
  obtain ⟨J, H, _, hH, hcomp⟩ := hh
  obtain ⟨k, R, hk, hsmall⟩ := hs (threshold c) (threshold_pos hc)
  have hb : 1 ≤ buffer L J k := Nat.mul_pos (by omega) hk
  refine ⟨buffer L J k, max R 1, max (cost k H c) (cost k H c ^ 2), hb,
    (cost_pos hk hH hc).trans_le (le_max_left _ _), ?_⟩
  intro r hr hR t ht
  obtain ⟨hr₀, hr₁⟩ := max_le_iff.mp hr
  exact leg_of_shell hr₁ hk hc hH hi hcomp ht (hsmall r hr₀ hR t ht)

end IsingI.WireBound
end
