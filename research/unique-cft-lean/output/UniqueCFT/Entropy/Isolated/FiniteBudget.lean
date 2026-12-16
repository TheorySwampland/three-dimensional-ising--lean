module

public import UniqueCFT.Entropy.Isolated.FiniteAdjacent
public import UniqueCFT.Entropy.Isolated.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Summing over adjacent caps. The period and the available arm
length double in tandem, leaving the same multiplier at every step. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Isolated

open Geometry.Pulse Pulse Sweep PulseWord.Algebra Set Filter
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {F : VonNeumannAlgebra H}
    {L m e R : ℝ} {g : ℕ → ℝ → ℝ} {j : ℕ}

theorem finite_initial (hΩ : ‖Ω‖ = 1) (hv : PlanarRigid Ω M)
    (ha : FiniteAdjacent Ω M j R (g j R)) (hg : 0 ≤ g j R)
    (hm : 0 < m) (hL : 2*m < L) (he : 0 < e) (hr : e < R) (hs : 2*R*e < m^2)
    (hf : Factor F) (hi : F ≤ M (shallowWindow L m e)) :
    mutualInfo Ω F (M (capWindow (2*R) L)).commutant -
      mutualInfo Ω F (M (broadCap R L m 0)).commutant ≤ (1+2*L/((1/2)^j*R))*g j R := by
  have hl := (mul_pos two_pos hm).trans hL
  have ht := ha.read (x := 0) hΩ hv hg hl hm le_rfl he hr hs (broadCap_open R L m 0)
    (broadCap_bounded _ _ _ _) (broadCap_above _ _ _ _)
    (by rw [atX_zero]; exact broadCap_initial hl)
    (by rw [atX_zero]; exact broadPrior_initial hm (he.trans hr) hs) hf
    (by rw [atX_zero,slice_self]; exact hi)
  have hR := he.trans hr
  rw [atX_zero] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right
    (add_le_add_right (div_le_div_of_nonneg_right (by linarith only [hl]) (by positivity)) _) hg)

theorem finite_length (n j : ℕ) (R : ℝ) :
    (1/2:ℝ)^(n+j)*(4^n*R) = 2^n*((1/2)^j*R) := by
  rw [pow_add,show (2:ℝ)^n = (1/2)^n*4^n by rw [← mul_pow]; norm_num]
  ring

theorem finite_step (hΩ : ‖Ω‖ = 1) (hp : PlanarLocal M) (hv : PlanarRigid Ω M)
    (hm : 0 < m) (hL : 2*m < L) (he : 0 < e) (hr : e < R) (hs : 2*R*e < m^2)
    (hf : Factor F) (hi : F ≤ M (shallowWindow L m e))
    (n : ℕ) (ha : FiniteAdjacent Ω M (n+j) (4^n*R) (g (n+j) (4^n*R)))
    (hg : 0 ≤ g (n+j) (4^n*R)) :
    mutualInfo Ω F (M (broadCap R L m n)).commutant -
      mutualInfo Ω F (M (broadCap R L m (n+1))).commutant ≤
        (1+2*L/((1/2)^j*R))*g (n+j) (4^n*R) := by
  have hl := (mul_pos two_pos hm).trans hL
  have hR := he.trans hr
  have hd : 2^n*m ≤ 3*(2^n*m) := by linarith only [show 0 < 2^n*m by positivity]
  have ht := ha.read hΩ hv hg (by positivity) (by positivity) hd he
    (hr.trans_le (radius_ge hR n)) (margin_lt hs n) (broadCap_open R L m (n+1))
    (broadCap_bounded _ _ _ _) (broadCap_above _ _ _ _)
    (broadCap_increasing hm hL hR (Nat.le_succ n)) (broadPrior_disjoint hm hR hs n)
    hf (hi.trans (hp.isotone (broadSlice_contains hL n)))
  have hdv : 2*2^n*L / ((1/2)^(n+j)*(4^n*R)) = 2*L/((1/2)^j*R) := by
    rw [finite_length,show 2*2^n*L = 2^n*(2*L) by ring,
      mul_div_mul_left _ _ (by positivity)]
  rw [hdv] at ht
  exact ht

theorem finiteBoundAt_of_adjacent (hΩ : ‖Ω‖ = 1) (hp : PlanarLocal M) (hv : PlanarRigid Ω M)
    (ho : OpenLimit M) (hg : ∀ n : ℕ, 0 ≤ g (n+j) (4^n*R))
    (ha : ∀ n : ℕ, FiniteAdjacent Ω M (n+j) (4^n*R) (g (n+j) (4^n*R)))
    (hc : Summable (fun n : ℕ => g (n+j) (4^n*R))) : FiniteBoundAt Ω M g R j := by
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
    ((hc.hasSum.tendsto_sum_nat.const_add (g j R)).const_mul (1+2*L/((1/2)^j*R)))
  apply Eventually.of_forall
  intro n
  dsimp only
  induction n with
  | zero =>
    rw [Finset.range_zero,Finset.sum_empty,add_zero]
    have h₀ : FiniteAdjacent Ω M (0+j) (4^0*R) (g (0+j) (4^0*R)) := @ha 0
    simp only [pow_zero,one_mul,zero_add] at h₀
    exact finite_initial hΩ hv h₀ (by simpa using hg 0) hm hL he hr hs hf hi
  | succ n ih =>
    rw [Finset.sum_range_succ,← add_assoc,mul_add]
    linarith only [ih,finite_step hΩ hp hv hm hL he hr hs hf hi n (ha n) (hg n)]

end UniqueCFT.Entropy.Isolated
end
