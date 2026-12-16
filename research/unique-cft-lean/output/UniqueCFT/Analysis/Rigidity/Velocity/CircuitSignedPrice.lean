module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitSpanWork
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The rate decreases with the logarithm of elapsed length. Only
the positive part of the product of the residual and the change
of logarithm has to be charged. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset Real
open scoped Classical RealInnerProductSpace

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup X] {p V : ℕ → E} {n : ℕ}
    {J : Fin (n+1) → E} {w α : Fin (n+1) → ℝ} {ε C : ℝ} {u : ℝ → ℝ}

def signedTime (v : ℕ → X) (s : Finset ℕ) (ρ : ℕ → ℝ) :=
  ∑ i ∈ bendSites s, max 0 ((nextLog v s i - prevLog v s i)*ρ i)

def signedPrice (p : ℕ → E) (J : Fin (n+1) → E) (w α : Fin (n+1) → ℝ) :=
  signedTime (clock p) (sites Fin.val w) (residual p Fin.val J w α)

theorem signedPrice_nonneg : 0 ≤ signedPrice p J w α :=
  sum_nonneg fun _ _ => le_max_left _ _

theorem signedPrice_le_span : signedPrice p J w α ≤ spanPrice p J w α := by
  unfold signedPrice signedTime spanPrice timePrice
  refine sum_le_sum fun i _ => max_le (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ?_
  exact (le_abs_self _).trans_eq (by rw [abs_mul,abs_sub_comm,mul_comm])

private theorem signed_drop (hu : Blend u C ε) (hε : 0 ≤ ε) (x y z : ℝ) :
    (u x-u y)*z ≤ ε * max 0 ((y-x)*z) := by
  have h₀ := mul_nonneg hε (le_max_left 0 ((y-x)*z))
  have hh := mul_le_mul_of_nonneg_left (le_max_right 0 ((y-x)*z)) hε
  rw [← mul_assoc] at hh
  rcases le_total x y with h|h
  · rcases le_total 0 z with hz|hz
    · exact (mul_le_mul_of_nonneg_right (hu.drop x y h) hz).trans hh
    exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hu.anti h)) hz).trans h₀
  rcases le_total 0 z with hz|hz
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hu.anti h)) hz).trans h₀
  exact (mul_le_mul_of_nonpos_right (show ε*(y-x) ≤ u x-u y by
    linarith only [hu.drop y x h]) hz).trans hh

private theorem signed_variation (hu : Blend u C ε) (hε : 0 ≤ ε)
    (v : ℕ → X) (s : Finset ℕ) (ρ : ℕ → ℝ) (A : ℕ × ℕ → ℝ) (b : ℕ → ℝ)
    (hb : ∀ k, 0 ≤ b k)
    (he : ∀ q ∈ gaps s, A q = ρ q.1 - ρ q.2 + b q.2)
    (h₀ : ∀ hs : s.Nonempty, 0 ≤ ρ (s.min' hs))
    (h₁ : ∀ hs : s.Nonempty, ρ (s.max' hs) = 0) :
    (∑ q ∈ gaps s, A q) ≤ (∑ q ∈ gaps s, u (log ‖chord v q‖)*A q) +
      ε*signedTime v s ρ := by
  rcases s.eq_empty_or_nonempty with hs|hs
  · simp [hs,gaps,signedTime,bendSites]
  let t := (gaps s).image Prod.snd
  let H := fun i => if i ∈ t then prevLog v s i else nextLog v s i
  let f := fun i => (u (H i)-1)*ρ i
  let g := fun i => max 0 ((nextLog v s i - prevLog v s i)*ρ i)
  have ht : 0 ≤ ∑ q ∈ gaps s, (f q.1-f q.2) := by
    rw [gaps_difference hs]
    unfold f
    rw [h₁ hs,mul_zero,sub_zero]
    exact mul_nonneg (sub_nonneg.mpr (hu.bounds _).1) (h₀ hs)
  have ha (q : ℕ × ℕ) (hq : q ∈ gaps s) :
      (f q.1-f q.2) + A q ≤ u (log ‖chord v q‖)*A q +
        ε*(if q.1 ∈ t then g q.1 else 0) := by
    have hh : H q.2 = log ‖chord v q‖ := by
      rw [show H q.2 = prevLog v s q.2 from ite_eq_left (mem_image_of_mem Prod.snd hq)]
      exact prevLog_eq v hq
    have hi : (u (H q.1)-u (log ‖chord v q‖))*ρ q.1 ≤
        ε*(if q.1 ∈ t then g q.1 else 0) := by
      by_cases hm : q.1 ∈ t
      · rw [ite_eq_left hm,show H q.1 = prevLog v s q.1 from ite_eq_left hm,
          ←nextLog_eq v hq]
        exact signed_drop hu hε _ _ _
      rw [ite_eq_right hm,show H q.1 = nextLog v s q.1 from ite_eq_right hm,
        nextLog_eq v hq,sub_self,zero_mul,mul_zero]
    unfold f
    rw [hh,he q hq]
    linarith only [hi,mul_nonneg (sub_nonneg.mpr (hu.bounds (log ‖chord v q‖)).1) (hb q.2)]
  have hx : bendSites s = ((gaps s).image Prod.fst).filter (· ∈ t) := by
    ext
    rw [bendSites,mem_inter,mem_filter]
  have hy := sum_le_sum (s := gaps s) ha
  rw [sum_add_distrib,sum_add_distrib,←mul_sum] at hy
  rw [signedTime,hx,sum_filter,sum_image (gap_fst_injective s)]
  exact (le_add_of_nonneg_left ht).trans hy

theorem signed_charge (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ α i)
    (hJ : net J w = 0) (hm : (∑ i, w i * ⟪J i,p i⟫) = -(∑ i, w i * α i))
    (hε : 0 ≤ ε) (hu : Blend u C ε) (t : ℕ → X) :
    (∑ q ∈ gaps (sites Fin.val w), ⟪flow Fin.val J w q.1,chord p q⟫) ≤
      charge p J w (fun q => u (log ‖chord t q‖)) +
        ε * signedTime t (sites Fin.val w) (residual p Fin.val J w α) := by
  refine signed_variation hu hε t (sites Fin.val w) (residual p Fin.val J w α)
    (fun q => ⟪flow Fin.val J w q.1,chord p q⟫) (received Fin.val w α)
    (fun _ => received_nonneg hw ha) (fun _ hq => residual_gap hq p J α) ?_ ?_
  · intro hs
    rw [residual_first (fun j hj => min'_le _ j hj)]
    exact received_nonneg hw ha
  intro hs
  exact residual_last (fun j hj => le_max' _ j hj) hJ hm

theorem signed_span_charge (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ α i)
    (hJ : net J w = 0) (hm : (∑ i, w i * ⟪J i,p i⟫) = -(∑ i, w i * α i))
    (hε : 0 ≤ ε) (hu : Blend u C ε) :
    (∑ q ∈ gaps (sites Fin.val w), ⟪flow Fin.val J w q.1,chord p q⟫) ≤
      charge p J w (fun q => u (log (duration p q))) + ε * signedPrice p J w α := by
  refine (signed_charge hw ha hJ hm hε hu (clock p)).trans_eq ?_
  apply congrArg (· + ε * signedPrice p J w α)
  exact sum_congr rfl fun q hq => by simp only [clock_duration p hq]

theorem signed_work (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ α i)
    (hJ : net J w = 0) (hm : (∑ i, w i * ⟪J i,p i⟫) = -(∑ i, w i * α i))
    (hε : 0 ≤ ε) (hf : Blend u C ε)
    (hv : ∀ q ∈ gaps (sites Fin.val w),
      ‖chord V q - Blend.ray u (chord p q)‖ ≤ 2*ε*‖chord p q‖) :
    (∑ i, ⟪w i • J i,V i⟫) ≤ (∑ i, ⟪w i • J i,p i⟫) +
      ε * (3 * cost (fun i => ‖p (i+1)-p i‖) n Fin.val J w + signedPrice p J w α) := by
  have hp := signed_span_charge hw ha hJ hm hε hf
  have ht := (abs_le.mp (gap_time hJ hf hε p)).1
  have hg := (gap_error hJ p V (fun q => u (log ‖chord p q‖)) (by positivity) hv).1
  rw [gap_sum hJ V,gap_sum hJ p]
  simp only [charge,chord] at hp ht hg
  linarith only [hp,ht,hg]

end UniqueCFT.Rigidity.Velocity.Circuit
end
