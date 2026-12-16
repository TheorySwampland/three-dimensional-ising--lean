module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitRates
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitGapError
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitSummation
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitSample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Normalize each small packet by the rate at its largest scale.
The prefix inequality then preserves the full signed work with
coefficient one, even if this work is negative. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p V : ℕ → E} {n : ℕ} {J : Fin (n+1) → E} {w : Fin (n+1) → ℝ} {C ε : ℝ}

theorem Prefix.work (h : Prefix p Fin.val J w) (hn : net J w = 0) (hc : 1 ≤ C)
    (hε : 0 ≤ ε)
    (hv : ∀ q ∈ gaps (sites Fin.val w), rate (chord p q) (chord V q) ∈ Icc (1:ℝ) C ∧
      ‖chord V q-rate (chord p q) (chord V q) • chord p q‖ ≤ ε*‖chord p q‖)
    (hr : ∀ a ∈ gaps (sites Fin.val w), ∀ b ∈ gaps (sites Fin.val w),
      0 < ‖chord p a‖ → ‖chord p a‖ ≤ ‖chord p b‖ →
      rate (chord p b) (chord V b) ≤ rate (chord p a) (chord V a)+ε) :
    ∃ m ∈ Icc (1:ℝ) C, (∑ i, ⟪w i • J i,V i⟫) ≤
      m * (∑ i, ⟪w i • J i,p i⟫) +
        2*ε*cost (fun i => ‖p (i+1)-p i‖) n Fin.val J w := by
  let G := gaps (sites Fin.val w)
  let d (q : ℕ × ℕ) := ‖chord p q‖
  let A (q : ℕ × ℕ) := ⟪flow Fin.val J w q.1,chord p q⟫
  let k (q : ℕ × ℕ) := rate (chord p q) (chord V q)
  have hz (q : ℕ × ℕ) (_ : q ∈ G) (he : ¬ 0 < d q) : A q = 0 := by
    unfold A
    rw [norm_le_zero_iff.mp (not_lt.mp he),inner_zero_right]
  obtain ⟨m,hm,hs⟩ := prefix_rates (S := G) (A := A) (d := d) (r := k)
    hc hε h hz (fun q hq => (hv q hq).1) hr
  obtain ⟨hu,hb⟩ := gap_error hn p V k hε (fun q hq => (hv q hq).2)
  refine ⟨m,hm,?_⟩
  rw [gap_sum hn V,gap_sum hn p]
  change -(∑ q ∈ G, ⟪flow Fin.val J w q.1,chord V q⟫) ≤
    m * (-(∑ q ∈ G, A q)) + 2*ε*cost (fun i => ‖p (i+1)-p i‖) n Fin.val J w
  linarith only [hs,hu,mul_le_mul_of_nonneg_left hb hε]

theorem normalize_packet {R B D P T m : ℝ} (hc : 1 ≤ C) (hm : m ∈ Icc (1:ℝ) C)
    (hr : 0 ≤ R) (hd : 0 ≤ D) (hb : 0 ≤ B) (hε : 0 ≤ ε)
    (hlo : R-C*D ≤ T) (hhi : T ≤ m*P+2*ε*B) : R/C ≤ P+2*ε*B+C*D := by
  have hm' := one_pos.trans_le hm.1
  have hc' := one_pos.trans_le hc
  apply (div_le_div_of_nonneg_left hr hm' hm.2).trans
  rw [div_le_iff₀ hm']
  linarith only [hlo,hhi,le_mul_of_one_le_right (by positivity : 0 ≤ 2*ε*B) hm.1,
    le_mul_of_one_le_right (by positivity : 0 ≤ C*D) hm.1]

end UniqueCFT.Rigidity.Velocity.Circuit
end
