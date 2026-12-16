module

public import UniqueCFT.Lattice.Report.Vector.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform convergence in the radial norm. The price of a finite
trial controls all inner coordinates and the tails of the actual
state control the remaining layers. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D Filter Set Radial
open scoped Classical ENNReal

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n : ℕ} {w : Weight} {a : P.menu.A}

theorem Protocol.all_prices (P : Protocol ν p) :
    ∃ C > (0:ℝ), ∀ j, P.price j ≤ C * (3/4:ℝ)^j := by
  obtain ⟨B,hB,h⟩ := P.price_geometric
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let f := fun j : ℕ => P.price j / (3/4:ℝ)^j
  have hf (j : ℕ) : 0 ≤ f j := div_nonneg (P.price_nonneg _) (by positivity)
  have hp := Finset.sum_nonneg (s := Finset.range N) (fun j _ => hf j)
  refine ⟨B+∑ j ∈ Finset.range N, f j,add_pos_of_pos_of_nonneg hB hp,?_⟩
  intro j
  rcases lt_or_ge j N with h'|h'
  · rw [← div_le_iff₀ (by positivity : 0 < (3/4:ℝ)^j)]
    exact (Finset.single_le_sum (f := f) (fun k _ => hf k) (Finset.mem_range.mpr h')).trans
      (le_add_of_nonneg_left hB.le)
  exact (hN _ h').trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hp) (by positivity))

theorem Protocol.envelope_price (P : Protocol ν p) (w : Weight) (k : ℕ) :
    P.envelope w (k+1) ≤ w.value^(k+1) * P.price k := by
  rw [envelope,price]
  refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ?_) (pow_nonneg w.pos.le _)
  exact div_nonneg (Reach.budget_nonneg _ _ _) (mul_pos P.menu.pos P.menu.pos).le

namespace Radial.Step

variable (D : Step P n w a) {C : ℝ} {W : Allowed P s} {Y : Allowed P (s*n)}

def parameter : Gain P := fun _ W => D.gain (W.radial w a)

theorem sample_is_realized (z : Space P.menu.A × Space P.menu.A)
    (hz : z ∈ Samples P n w a D.slot D.parameter) :
    ∃ (d : ℕ) (W : Allowed P d) (Y : Allowed P (d*n)), D.Realized W Y ∧
      z = (W.radial w a,Y.radial w a) := by
  obtain ⟨d,W,Y,_,h,hi,he⟩ := hz
  exact ⟨d,W,Y,⟨h,hi⟩,he⟩

theorem radial_rate_pos (w : Weight) : 0 < w.value * (3/4) :=
  mul_pos w.pos (by norm_num)

theorem sample_error (hc : 0 < C) (hp : ∀ j, P.price j ≤ C * (3/4:ℝ)^j)
    (h : D.Realized W Y) (j : ℕ) :
    ‖D.vectorTrial j (W.radial w a) - Y.radial w a‖ ≤
      2*C * ((w.value * (3/4))^8)^j := by
  have hw := w.pos
  refine norm_le_points (by positivity) fun k y => ?_
  change |D.vectorTrial j (W.radial w a) k y - Y.radial w a k y| ≤ _
  rcases le_or_gt k (8*j) with hk|hk
  · let f := fun x => D.trial (8*j) x (W.radial w a) - Y.q a x
    have hf (x) : |f x| ≤ C * (3/4:ℝ)^(8*j) :=
      (Real.dist_eq _ _).symm.le.trans ((h.trial_dist _ _).trans (hp _))
    have ht := height_bound w a (by positivity : 0 ≤ C * (3/4:ℝ)^(8*j)) hf hk y
    rw [D.vectorTrial_apply,scalarLayer,Allowed.radial_apply]
    refine le_trans (le_of_eq (congrArg abs ?_)) (ht.trans_eq ?_)
    · cases k <;> simp only [layer,f] <;> ring
    · rw [← pow_mul,← pow_mul,mul_pow]
      ring
  rw [D.vectorTrial_off hk,zero_sub,abs_neg,← Real.norm_eq_abs]
  refine (norm_le_pi_norm (Y.radial w a k) y).trans ((Y.radial_mem w a k).trans ?_)
  cases k with
  | zero => omega
  | succ k =>
    have hr := pow_le_pow_of_le_one (radial_rate_pos w).le w.hi.le (Nat.le_of_lt_succ hk)
    have hb : w.value ≤ 2 := by linarith only [w.hi]
    refine (P.envelope_price w k).trans ((mul_le_mul_of_nonneg_left (hp k)
      (pow_nonneg hw.le _)).trans ?_)
    rw [← pow_mul]
    have ht := mul_le_mul_of_nonneg_right
      (mul_le_mul hb hr (pow_nonneg (radial_rate_pos w).le _) (by norm_num)) hc.le
    rw [mul_pow] at ht
    exact (le_of_eq (by rw [pow_succ]; ring)).trans (ht.trans_eq (by ring))

theorem closure_bound {E : Type*} [TopologicalSpace E] {f : E → ℝ} {A : Set E} {b : ℝ}
    (hf : Continuous f) (h : ∀ x ∈ A, f x ≤ b) : ∀ x ∈ closure A, f x ≤ b := by
  exact fun _ hx => closure_minimal (t := {x | f x ≤ b}) h (isClosed_le hf continuous_const) hx

set_option synthInstance.maxHeartbeats 100000 in
theorem value_control :
    ∃ C > (0:ℝ), ∀ j (u v : Space P.menu.A), (u,v) ∈ closure (Samples P n w a D.slot D.parameter) →
      ‖D.vectorTrial j u - v‖ ≤ C * ((w.value * (3/4))^8)^j := by
  obtain ⟨C,hc,hp⟩ := P.all_prices
  refine ⟨2*C,by positivity,?_⟩
  intro j u v hz
  let f := fun z : Space P.menu.A × Space P.menu.A => ‖D.vectorTrial j z.1 - z.2‖
  have ht : Continuous f :=
    (((D.vectorTrial_continuous j).comp continuous_fst).sub continuous_snd).norm
  have hs : ∀ z ∈ Samples P n w a D.slot D.parameter, f z ≤ 2*C * ((w.value * (3/4))^8)^j := by
    intro z hh
    obtain ⟨_,W,Y,h',rfl⟩ := D.sample_is_realized z hh
    exact D.sample_error hc hp h' j
  exact closure_bound ht hs (u,v) hz

end Radial.Step
end UniqueCFT.Report
end
