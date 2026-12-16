module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitThresholdStep
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Summation over chord lengths with a signed error allowed at
every proper cut. Removing a longest chord adds its flow to the
external budget for the shorter family. Each removal costs at
most a fixed multiple of the original total transport cost. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset Set
open scoped Classical

variable {ι : Type*} {S : Finset ι} {d w A r : ι → ℝ} {K ε η C M T : ℝ}

theorem threshold_bound (hK : 0 ≤ K) (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (hd : ∀ i ∈ S, 0 ≤ d i) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hA : ∀ i ∈ S, |A i| ≤ w i*d i)
    (hp : properCost K M S d w A)
    (hr : ∀ i ∈ S, ∀ j ∈ S, comparable ε η (d i) (d j) (r i) (r j))
    (a : ι) (ha : a ∈ S) (hm : ∀ i ∈ S, d i ≤ d a)
    (hT : M*d a + (∑ i ∈ S, w i*d i) ≤ T) :
    r a * (∑ i ∈ S, A i) ≤ (∑ i ∈ S, r i*A i) + (K+1)*ε*(S.card:ℝ)*T := by
  induction S using Finset.strongInductionOn generalizing a M with
  | _ S ih =>
    let U := S.erase a
    have hu : U ⊂ S := erase_ssubset ha
    have hw' (i) (hi : i ∈ U) := hw i (hu.1 hi)
    have hd' (i) (hi : i ∈ U) := hd i (hu.1 hi)
    have hA' (i) (hi : i ∈ U) := hA i (hu.1 hi)
    have hr' (i) (hi : i ∈ U) (j) (hj : j ∈ U) := hr i (hu.1 hi) j (hu.1 hj)
    have hM' := add_nonneg hM (hw a ha)
    have hcost : 0 ≤ ∑ i ∈ U, w i*d i :=
      sum_nonneg fun i hi => mul_nonneg (hw' i hi) (hd' i hi)
    have ht : (M+w a)*d a + (∑ i ∈ U, w i*d i) ≤ T := by
      rw [add_mul,add_assoc]
      rw [← add_sum_erase S (fun i => w i*d i) ha] at hT
      exact hT
    have ht' := mul_nonneg hM' (hd a ha)
    have ht₀ := (add_nonneg ht' hcost).trans ht
    have he : S.card = U.card + 1 := (card_erase_add_one ha).symm
    rw [← add_sum_erase _ A ha,← add_sum_erase S (fun i => r i*A i) ha,
      he,Nat.cast_add,Nat.cast_one,mul_add]
    change _ + r a * (∑ i ∈ U, A i) ≤ (_ + ∑ i ∈ U, r i*A i) + _
    rcases U.eq_empty_or_nonempty with h|h
    · rw [h,sum_empty,sum_empty,Finset.card_empty,Nat.cast_zero]
      linarith only [mul_nonneg (mul_nonneg (add_nonneg hK zero_le_one) hε) ht₀]
    obtain ⟨b,hb,hmax⟩ := U.exists_max_image d h
    have hba := hm b (hu.1 hb)
    have hb' := mul_le_mul_of_nonneg_left hba hM'
    have hnew := (add_le_add_left hb' (∑ i ∈ U, w i*d i)).trans ht
    have hh := ih U hu hM' hd' hw' hA' (hp.erase ha hm) hr' b hb hmax hnew
    have hs : |∑ i ∈ U, A i| ≤ ∑ i ∈ U, w i*d i :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum hA')
    have had : (M+w a)*d a ≤ T := (le_add_of_nonneg_right hcost).trans ht
    have hAt := hs.trans ((le_add_of_nonneg_left ht').trans ht)
    have hz (h : d b = 0) : (∑ i ∈ U, A i) = 0 := by
      apply sum_eq_zero
      intro i hi
      have hd₀ := (hd' i hi).antisymm ((hmax i hi).trans_eq h)
      exact abs_nonpos_iff.mp ((hA' i hi).trans_eq (by rw [← hd₀,mul_zero]))
    have hstep := threshold_step hK hε ht₀ hM' (hd' b hb) hba had hAt hz
      (fun h => hp.long ha (hd' b hb) h hmax) (hr b (hu.1 hb) a ha) (hr a ha b (hu.1 hb))
    linarith only [hstep,hh]

theorem threshold (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hd : ∀ i ∈ S, 0 ≤ d i) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hA : ∀ i ∈ S, |A i| ≤ w i*d i) (hp : properCost K 0 S d w A)
    (hr : ∀ i ∈ S, ∀ j ∈ S, comparable ε η (d i) (d j) (r i) (r j))
    (a : ι) (ha : a ∈ S) (hm : ∀ i ∈ S, d i ≤ d a) :
    r a * (∑ i ∈ S, A i) ≤ (∑ i ∈ S, r i*A i) +
      (K+1)*ε*(S.card:ℝ)*(∑ i ∈ S, w i*d i) :=
  threshold_bound hK hε le_rfl hd hw hA hp hr a ha hm (by rw [zero_mul,zero_add])

theorem threshold_rates (hK : 0 ≤ K) (hε : 0 ≤ ε) (hC : 1 ≤ C)
    (hd : ∀ i ∈ S, 0 ≤ d i) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hA : ∀ i ∈ S, |A i| ≤ w i*d i) (hp : properCost K 0 S d w A)
    (hb : ∀ i ∈ S, r i ∈ Icc (1:ℝ) C)
    (hr : ∀ i ∈ S, ∀ j ∈ S, comparable ε η (d i) (d j) (r i) (r j)) :
    ∃ m ∈ Icc (1:ℝ) C, m * (∑ i ∈ S, A i) ≤ (∑ i ∈ S, r i*A i) +
      (K+1)*ε*(S.card:ℝ)*(∑ i ∈ S, w i*d i) := by
  rcases S.eq_empty_or_nonempty with h|h
  · exact ⟨1,⟨le_rfl,hC⟩,by simp [h]⟩
  obtain ⟨a,ha,hm⟩ := S.exists_max_image d h
  exact ⟨r a,hb a ha,threshold hK hε hd hw hA hp hr a ha hm⟩

end UniqueCFT.Rigidity.Velocity.Circuit
end
