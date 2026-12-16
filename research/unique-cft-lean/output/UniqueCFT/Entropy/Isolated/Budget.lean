module

public import UniqueCFT.Entropy.Isolated.Adjacent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The isolated cap budget

Every adjacent pair is compared while both windows are bounded. Only
the final one-sided matrix information is taken to an unbounded
half-plane. There is no duality assumption for an infinite strip.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Isolated

open Geometry.Pulse Pulse Sweep PulseWord.Algebra Set Filter
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {F : VonNeumannAlgebra H}
    {L m e R : ℝ} {g : ℝ → ℝ}

theorem broadCap_bounded (R L m : ℝ) (n : ℕ) : Bornology.IsBounded (broadCap R L m n) :=
  (window_atX _ (window_cap _ _)).bounded

theorem adjacent_initial (hΩ : ‖Ω‖ = 1) (hv : PlanarRigid Ω M)
    (ha : Adjacent Ω M R (g R)) (hg : 0 ≤ g R)
    (hm : 0 < m) (hL : 2*m < L) (he : 0 < e) (hr : e < R) (hs : 2*R*e < m^2)
    (hf : Factor F) (hi : F ≤ M (shallowWindow L m e)) :
    mutualInfo Ω F (M (capWindow (2*R) L)).commutant -
      mutualInfo Ω F (M (broadCap R L m 0)).commutant ≤ L*g R := by
  have hl := (mul_pos two_pos hm).trans hL
  have ht := ha.read (x := 0) hΩ hv hg hl hm le_rfl he hr hs (broadCap_open R L m 0)
    (broadCap_bounded _ _ _ _) (broadCap_above _ _ _ _)
    (by rw [atX_zero]; exact broadCap_initial hl)
    (by rw [atX_zero]; exact broadPrior_initial hm (he.trans hr) hs) hf
    (by rw [atX_zero,slice_self]; exact hi)
  simpa only [atX_zero] using ht

theorem adjacent_step (hΩ : ‖Ω‖ = 1) (hp : PlanarLocal M) (hv : PlanarRigid Ω M)
    (hm : 0 < m) (hL : 2*m < L) (he : 0 < e) (hr : e < R) (hs : 2*R*e < m^2)
    (hf : Factor F) (hi : F ≤ M (shallowWindow L m e))
    (n : ℕ) (ha : Adjacent Ω M (4^n*R) (g (4^n*R))) (hg : 0 ≤ g (4^n*R)) :
    mutualInfo Ω F (M (broadCap R L m n)).commutant -
      mutualInfo Ω F (M (broadCap R L m (n+1))).commutant ≤ stepCost R L g n := by
  have hl := (mul_pos two_pos hm).trans hL
  have hR := he.trans hr
  have hd : 2^n*m ≤ 3*(2^n*m) := by linarith only [show 0 < 2^n*m by positivity]
  exact ha.read hΩ hv hg (by positivity) (by positivity) hd he
    (hr.trans_le (radius_ge hR n)) (margin_lt hs n) (broadCap_open _ _ _ _)
    (broadCap_bounded _ _ _ _) (broadCap_above _ _ _ _)
    (broadCap_increasing hm hL hR (Nat.le_succ n)) (broadPrior_disjoint hm hR hs n)
    hf (hi.trans (hp.isotone (broadSlice_contains hL n)))

theorem boundAt_of_adjacent (hΩ : ‖Ω‖ = 1) (hp : PlanarLocal M) (hv : PlanarRigid Ω M)
    (ho : OpenLimit M) (hg : ∀ n : ℕ, 0 ≤ g (4^n*R))
    (ha : ∀ n : ℕ, Adjacent Ω M (4^n*R) (g (4^n*R)))
    (hc : ∀ L, Summable (stepCost R L g)) : BoundAt Ω M g R := by
  intro L m e hm hL he hr hs
  apply chargeAt_le
  intro F hf hi
  apply ENNReal.ofReal_le_ofReal
  have hl := (mul_pos two_pos hm).trans hL
  have hR := he.trans hr
  have ht := ho.exterior hp.isotone hΩ hf (broadCap_increasing hm hL hR)
    (broadCap_open R L m) (broadCap_cover hm hL hR)
    (hi.trans (hp.isotone ((shallow_inside hm hr).trans (broadCap_initial hl))))
  apply le_of_tendsto_of_tendsto
    (ht.const_sub (mutualInfo Ω F (M (capWindow (2*R) L)).commutant))
    ((hc L).hasSum.tendsto_sum_nat.const_add (L*g R))
  apply Eventually.of_forall
  intro n
  dsimp only
  induction n with
  | zero =>
    rw [Finset.range_zero,Finset.sum_empty,add_zero]
    have h₀ : Adjacent Ω M (4^0*R) (g (4^0*R)) := @ha 0
    simp only [pow_zero,one_mul] at h₀
    exact adjacent_initial hΩ hv h₀ (by simpa using hg 0)
      hm hL he hr hs hf hi
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith only [ih,adjacent_step hΩ hp hv hm hL he hr hs hf hi n (ha n) (hg n)]

end UniqueCFT.Entropy.Isolated
end
