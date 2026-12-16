module

public import UniqueCFT.Lattice.Report.Restart.Record
public import UniqueCFT.Lattice.Report.Restart.Radial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A restart uses exactly the same original spins. Every predecessor
is allowed to change its slot. Only the last slot must agree in order
to compare all output letters, or equivalently their log-ratio states. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Restart

open QFTModel.Ising3D Filter
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n : ℕ} {r ε : ℝ}

def error (k : ℕ) := 2 * (1/2:ℝ)^k

theorem error_pos (k : ℕ) : 0 < error k := by unfold error; positivity

theorem error_succ (k : ℕ) : error (k+1) = error k / 2 := by
  rw [error,error,pow_succ]
  ring

theorem error_limit : Tendsto error atTop (𝓝 0) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul 2
  rw [mul_zero] at ht
  exact ht

structure Forgets (P : Protocol ν p) (n : ℕ) : Prop where
  contracts : ∀ {s : ℕ} {W V : Allowed P s} {Y Z : Allowed P (s*n)}
    {hn : 0 < n} {D : ℝ}, W.Follows Y hn (W.secondGain n) →
    V.Follows Z hn (V.secondGain n) → Close W V D → 0 < D → Close Y Z (D/2)
  letters : ∃ B : ℝ, 0 < B ∧ ∀ {s : ℕ} {W V : Allowed P s} {Y Z : Allowed P (s*n)}
    {hn : 0 < n} {D : ℝ}, W.Follows Y hn (W.secondGain n) →
    V.Follows Z hn (V.secondGain n) → Y.slot = Z.slot →
    Close W V D → 0 < D → LetterClose Y Z (B*D)

theorem Marker.forgets (M : Marker P) (hr : r < 1/2)
    (hf : tsupport ⇑p.test ⊆ Metric.closedBall 0 r) :
    ∀ᶠ n : ℕ in atTop, Forgets P n := by
  obtain ⟨B,hB,h⟩ := eventually_secondGain P hr hf
  filter_upwards [h,M.measured_contract hr hf,eventually_gt_atTop 0] with n hg hc hn
  have hh := cost_nonneg P
  refine ⟨hc, cost P * (B*n) + (n:ℝ)^3, by positivity,?_⟩
  intro s W V Y Z hn D hy hz hi hd hD
  exact hd.letter hD hy hz hi (hg hd hD)

namespace Forgets

variable (F : Forgets P n) {O U : Orbit P s n}

include F

theorem mark_close (ho : O.Measured) (hu : U.Measured) (k : ℕ) :
    Close (O.state k) (U.state k) (error k) := by
  induction k with
  | zero => simpa only [error,pow_zero,mul_one] using close_two (O.state 0) (U.state 0)
  | succ k ih =>
    have ha := O.follows k
    have hb := U.follows k
    rw [ho k] at ha
    rw [hu k] at hb
    rw [error_succ]
    exact F.contracts ha hb ih (error_pos k)

theorem letter_close (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ {s : ℕ} {O U : Orbit P s n}, O.Measured → U.Measured →
      (O.state k).slot = (U.state k).slot → LetterClose (O.state k) (U.state k) ε := by
  obtain ⟨B,_,h⟩ := F.letters
  have ht := error_limit.const_mul B
  rw [mul_zero] at ht
  obtain ⟨m,hm⟩ := eventually_atTop.mp (ht.eventually_le_const he)
  filter_upwards [eventually_ge_atTop (m+1)] with k hk
  obtain _ | j := k
  · omega
  have hj := hm j (Nat.le_of_succ_le_succ hk)
  intro s O U ho hu hi
  have ha := O.follows j
  have hb := U.follows j
  rw [ho j] at ha
  rw [hu j] at hb
  have hl := h ha hb hi (F.mark_close ho hu j) (error_pos j)
  exact fun z b => (hl z b).trans hj

theorem radial_close (w : Radial.Weight) (a : P.menu.A) (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ {s : ℕ} {O U : Orbit P s n}, O.Measured → U.Measured →
      (O.state k).slot = (U.state k).slot →
        dist ((O.state k).radial w a) ((U.state k).radial w a) ≤ ε := by
  obtain ⟨δ,hd,hr⟩ := uniform_radial P w he
  obtain ⟨η,hη,hq⟩ := uniform_q P hd
  filter_upwards [F.letter_close hη] with k hk
  intro s O U ho hu hi
  exact hr (hq (hk ho hu hi) a)

end Forgets

theorem Marker.measured_orbit (M : Marker P) (hr : r < 1/2)
    (hf : tsupport ⇑p.test ⊆ Metric.closedBall 0 r) :
    ∀ᶠ n : ℕ in atTop, ∀ (w : Radial.Weight) (a : P.menu.A) (ε : ℝ), 0 < ε →
      ∃ h : ℕ, ∀ s, ∀ O U : Orbit P s n, O.Measured → U.Measured →
        (∀ j < h, (O.state (j+1)).slot = (U.state (j+1)).slot) →
        dist ((O.state h).radial w a) ((U.state h).radial w a) ≤ ε := by
  filter_upwards [M.forgets hr hf] with n h w a ε he
  obtain ⟨k,hk⟩ := ((tendsto_add_atTop_nat 1).eventually (h.radial_close w a he)).exists
  exact ⟨k+1,fun _ _ _ ho hu hi => hk ho hu (hi k (Nat.lt_succ_self k))⟩

end UniqueCFT.Report.Restart
end
