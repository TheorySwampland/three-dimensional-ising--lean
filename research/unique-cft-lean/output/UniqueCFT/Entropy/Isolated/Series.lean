module

public import UniqueCFT.Entropy.Isolated.Enlargement
public import UniqueCFT.Entropy.Contact.Seam
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A single-colour estimate for a test next to the supporting line

The previously revealed shallow part misses the next cap. Thus the
single-period reading dominates the difference of successive exterior
readings, without any interchange of a join and a decreasing intersection.
Every step uses the same matrix factor, regardless of the period.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Isolated

open Geometry.Pulse Pulse Sweep PulseWord.Algebra Filter Set
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {F : VonNeumannAlgebra H}
    {L m d e R x c : ℝ} {A : Set ℂ}

theorem PeriodBound.compare (hb : PeriodBound Ω M R L m d e c) (hΩ : ‖Ω‖ = 1)
    (hp : PlanarLocal M) (hl : 0 ≤ L) (hc : 0 ≤ c) (hf : Factor F)
    (he : F ≤ M (atX x (slice L m d e))) (hi : F ≤ M A) (hu : A ⊆ above 0)
    (ha : Disjoint (atX x (prior d e)) A) :
    mutualInfo Ω F (M (atX x (capWindow (2*R) L))).commutant -
      mutualInfo Ω F (M A).commutant ≤ L*c := by
  have hr : join (M (above 0)).commutant (M (atX x (prior d e))) ≤ (M A).commutant :=
    join_le.mpr ⟨anti (hp.isotone hu),hp.locality ha⟩
  apply le_trans (sub_le_sub_left (hf.mutual_mono hΩ hr (Apart.symm (anti hi))) _)
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hl hc)).mp
    ((change_le hf he _ _ _).trans (hb x))

/-- The first cap has twice the original period and the original radius. -/
theorem initial_step (hb : PeriodBound Ω M R L m m e c)
    (hΩ : ‖Ω‖ = 1) (hp : PlanarLocal M) (hm : 0 < m) (hL : 2*m < L)
    (he : 0 < e) (hr : e < R) (hs : 2*R*e < m^2) (hc : 0 ≤ c)
    (hf : Factor F) (hi : F ≤ M (shallowWindow L m e)) :
    mutualInfo Ω F (M (capWindow (2*R) L)).commutant -
      mutualInfo Ω F (M (broadCap R L m 0)).commutant ≤ L*c := by
  have hl : 0 < L := (mul_pos two_pos hm).trans hL
  have hi' := hi.trans (hp.isotone ((shallow_inside hm hr).trans
    (broadCap_initial (m := m) hl)))
  simpa only [atX_zero] using hb.compare hΩ hp hl.le hc hf
    (show F ≤ M (atX 0 (slice L m m e)) by simpa only [atX_zero,slice_self] using hi)
    hi' (broadCap_above _ _ _ _)
    (by simpa only [atX_zero] using broadPrior_initial (L := L) hm (he.trans hr) hs)

/-- A reading with the longer period pays for the next expansion. -/
theorem expansion_step (n : ℕ)
    (hb : PeriodBound Ω M (4^n*R) (2*2^n*L) (2^n*m) (3*(2^n*m)) e c)
    (hΩ : ‖Ω‖ = 1) (hp : PlanarLocal M) (hm : 0 < m) (hL : 2*m < L)
    (he : 0 < e) (hr : e < R) (hs : 2*R*e < m^2) (hc : 0 ≤ c)
    (hf : Factor F) (hi : F ≤ M (shallowWindow L m e)) :
    mutualInfo Ω F (M (broadCap R L m n)).commutant -
      mutualInfo Ω F (M (broadCap R L m (n+1))).commutant ≤ 2*2^n*L*c := by
  have hl : 0 < L := (mul_pos two_pos hm).trans hL
  have ha := he.trans hr
  have hi' := hi.trans (hp.isotone (((shallow_inside hm hr).trans
    (broadCap_initial (m := m) hl)).trans (broadCap_increasing hm hL ha (Nat.zero_le (n+1)))))
  exact hb.compare hΩ hp (by positivity) hc hf
    (hi.trans (hp.isotone (broadSlice_contains hL n))) hi'
    (broadCap_above _ _ _ _) (broadPrior_disjoint hm ha hs n)

def stepCost (R L : ℝ) (g : ℝ → ℝ) (n : ℕ) := 2*2^n*L*g (4^n*R)

/-- No infinite-side information is ever subtracted. The numerical
series is taken before the supremum over finite factors. -/
theorem charge_series {g : ℝ → ℝ}
    (hΩ : ‖Ω‖ = 1) (hp : PlanarLocal M) (hm : 0 < m) (hL : 2*m < L)
    (he : 0 < e) (hr : e < R) (hs : 2*R*e < m^2)
    (hg : ∀ n : ℕ, 0 ≤ g (4^n*R))
    (hi : PeriodBound Ω M R L m m e (g R))
    (hb : ∀ n : ℕ, PeriodBound Ω M (4^n*R) (2*2^n*L) (2^n*m) (3*(2^n*m)) e (g (4^n*R)))
    (hc : Summable (stepCost R L g))
    (ht : ∀ F, Factor F → F ≤ M (shallowWindow L m e) →
      Tendsto (fun n => mutualInfo Ω F (M (broadCap R L m n)).commutant) atTop
        (𝓝 (mutualInfo Ω F (M (above 0)).commutant))) :
    chargeAt Ω (M (above 0)).commutant (M (capWindow (2*R) L)).commutant
      (M (shallowWindow L m e)) ≤ ENNReal.ofReal (L*g R + ∑' n, stepCost R L g n) := by
  apply chargeAt_le
  intro F hf hx
  apply ENNReal.ofReal_le_ofReal
  have ht' := (ht F hf hx).const_sub (mutualInfo Ω F (M (capWindow (2*R) L)).commutant)
  apply le_of_tendsto_of_tendsto ht' (hc.hasSum.tendsto_sum_nat.const_add (L*g R))
  apply Eventually.of_forall
  intro n
  dsimp only
  induction n with
  | zero =>
    rw [Finset.range_zero,Finset.sum_empty,add_zero]
    exact initial_step hi hΩ hp hm hL he hr hs (by simpa using hg 0) hf hx
  | succ n ih =>
    rw [Finset.sum_range_succ,stepCost]
    linarith only [ih,expansion_step n (hb n) hΩ hp hm hL he hr hs (hg n) hf hx]

end UniqueCFT.Entropy.Isolated
end
