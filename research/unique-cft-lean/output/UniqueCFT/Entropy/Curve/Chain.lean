module

public import UniqueCFT.Entropy.Curve.MixedLower
public import UniqueCFT.Entropy.Pulse.Charge
import Mathlib.Tactic.Linarith

/-! Exact chain rules and transfer of individual mixed increments.
The only real subtractions used on the continuous side follow a
proof of finiteness of the entire nonnegative increment. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open PulseWord.Algebra Filter
open scoped ENNReal Topology

variable {f g k : ℕ → ℝ} {a b c : ℝ≥0∞}

theorem Converges.diff (hf : Converges f a) (hg : Converges g b) (he : a = b + c) :
    Converges (fun n => f n - g n) c := by
  subst a
  have hc := (ENNReal.add_ne_top.mp hf.1).2
  refine ⟨hc,?_⟩
  have ht := hf.2.sub hg.2
  rwa [ENNReal.toReal_add hg.1 hc,add_sub_cancel_left] at ht

theorem LowerCost.middle (hf : LowerCost f a) (hg : LowerCost g b) (hk : LowerCost k c)
    (ht : Converges (fun n => f n + g n + k n) (a+b+c)) : Converges g b := by
  obtain ⟨hab,hc⟩ := ENNReal.add_ne_top.mp ht.1
  obtain ⟨ha,hb⟩ := ENNReal.add_ne_top.mp hab
  have hl := ht.2
  rw [ENNReal.toReal_add hab hc,ENNReal.toReal_add ha hb] at hl
  refine ⟨hb,tendsto_order.mpr ⟨fun _ hy => hg.eventually_lt hb hy,?_⟩⟩
  intro y hy
  let d := (y-b.toReal)/4
  have hd : 0 < d := div_pos (sub_pos.mpr hy) (by norm_num)
  filter_upwards [hl.eventually_lt_const (lt_add_of_pos_right _ hd),
    hf.eventually_lt ha (sub_lt_self _ hd),hk.eventually_lt hc (sub_lt_self _ hd)] with n hn hn₁ hn₂
  unfold d at hn hn₁ hn₂
  linarith only [hn,hn₁,hn₂,hy]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M D : Set ℂ → VonNeumannAlgebra H} {N : ℕ → ℝ}
    {S : Finset Site → Finset Site → ℝ} {P B Q C R A T E V : Set ℂ}

theorem comparison_chain (v : Vacuum Ω) (hx : Approximable (M V))
    (hi : join (M B) (D P) ≤ join (M C) (D Q))
    (hj : join (M C) (D Q) ≤ join (M A) (D R))
    (ha : Apart (join (M A) (D R)) (M V)) :
    comparison Ω M D P B R A V = comparison Ω M D P B Q C V + comparison Ω M D Q C R A V :=
  v.charge_inclusion hi hj ha hx

theorem IncrementTransfers.compose (h₁ : IncrementTransfers S N Ω M D P B Q C V)
    (h₂ : IncrementTransfers S N Ω M D Q C R A V) (v : Vacuum Ω)
    (hx : Approximable (M V)) (hi : join (M B) (D P) ≤ join (M C) (D Q))
    (hj : join (M C) (D Q) ≤ join (M A) (D R)) (ha : Apart (join (M A) (D R)) (M V)) :
    IncrementTransfers S N Ω M D P B R A V := by
  unfold IncrementTransfers at *
  exact (h₁.add h₂).congr (.of_forall fun n => (increment_chain S (N n) P B Q C R A V).symm)
    (comparison_chain v hx hi hj ha).symm

theorem IncrementTransfers.middle (h : IncrementTransfers S N Ω M D P B T E V)
    (h₁ : IncrementLower S N Ω M D P B Q C V) (h₂ : IncrementLower S N Ω M D Q C R A V)
    (h₃ : IncrementLower S N Ω M D R A T E V)
    (v : Vacuum Ω) (hx : Approximable (M V)) (hi : join (M B) (D P) ≤ join (M C) (D Q))
    (hj : join (M C) (D Q) ≤ join (M A) (D R)) (hk : join (M A) (D R) ≤ join (M E) (D T))
    (ha : Apart (join (M E) (D T)) (M V)) : IncrementTransfers S N Ω M D Q C R A V := by
  unfold IncrementLower at h₁ h₂ h₃
  unfold IncrementTransfers at h
  apply h₁.middle h₂ h₃
  refine h.congr (.of_forall fun n => ?_) ?_
  · dsimp only
    rw [increment_chain S (N n) P B R A T E V,increment_chain S (N n) P B Q C R A V]
  rw [comparison_chain v hx (hi.trans hj) hk ha,comparison_chain v hx hi hj (ha.mono hk le_rfl)]

theorem IncrementTransfers.first (h : IncrementTransfers S N Ω M D P B R A V)
    (h₁ : IncrementLower S N Ω M D P B Q C V) (h₂ : IncrementLower S N Ω M D Q C R A V)
    (v : Vacuum Ω) (hx : Approximable (M V)) (hi : join (M B) (D P) ≤ join (M C) (D Q))
    (hj : join (M C) (D Q) ≤ join (M A) (D R)) (ha : Apart (join (M A) (D R)) (M V)) :
    IncrementTransfers S N Ω M D P B Q C V := by
  unfold IncrementLower at h₁ h₂
  unfold IncrementTransfers at h
  exact h₁.left h₂ (h.congr (.of_forall fun n => increment_chain S (N n) P B Q C R A V)
    (comparison_chain v hx hi hj ha))

end UniqueCFT.Entropy.Sweep.Curve
end
