module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitThresholdGap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A negative shorter interval can be compared with a longer
positive interval if the two currents have controlled ratio. No
restriction is imposed on long negative intervals or short positive
ones. The reference is any longest positive interval. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Set Finset
open scoped RealInnerProductSpace Classical

variable {ι : Type*} {s : Finset ι} {r d w A : ι → ℝ} {ε C K T : ℝ}

private theorem ratio_bound (hε : 0 ≤ ε) (hK : 0 ≤ K) (hT : 0 ≤ T)
    (hd : ∀ i ∈ s, 0 ≤ d i) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hA : ∀ i ∈ s, |A i| ≤ w i*d i) (ht : ∀ i ∈ s, w i*d i ≤ T)
    (hp : ∀ i ∈ s, ∀ j ∈ s, A i < 0 → 0 < A j → d i < d j → w i ≤ K*w j)
    (hr : ∀ i ∈ s, ∀ j ∈ s, comparable ε 1 (d i) (d j) (r i) (r j))
    {b : ι} (hb : b ∈ s) (hb' : 0 < A b) (hm : ∀ i ∈ s, 0 < A i → d i ≤ d b)
    (i : ι) (hi : i ∈ s) : r b*A i ≤ r i*A i + (K+1)*ε*T := by
  have hz (j) (hj : j ∈ s) (ha : A j ≠ 0) : 0 < d j :=
    (hd j hj).lt_of_ne fun h => ha (abs_nonpos_iff.mp (by simpa [← h] using hA j hj))
  have ho : ε*T ≤ (K+1)*ε*T := by
    linarith only [mul_nonneg hK (mul_nonneg hε hT)]
  have hu := (hA i hi).trans (ht i hi)
  rcases lt_trichotomy (A i) 0 with hn|hn|hn
  · rcases le_or_gt (d b) (d i) with h|h
    · have he := (hr b hb i hi (hz b hb hb'.ne') h).1
      linarith only [mul_le_mul_of_nonpos_right he hn.le,
        mul_le_mul_of_nonneg_left (abs_le.mp hu).1 hε,ho]
    have hk := hp i hi b hb hn hb' h
    have he := (hr i hi b hb (hz i hi hn.ne) h.le).2.1
    have h₁ := mul_le_mul_of_nonneg_left he (hw i hi)
    have h₂ := mul_le_mul_of_nonneg_right hk (mul_nonneg hε (hd b hb))
    have h₃ := mul_le_mul_of_nonneg_left (ht b hb) (mul_nonneg hK hε)
    rcases le_or_gt (r i) (r b) with h'|h'
    · exact (mul_le_mul_of_nonpos_right h' hn.le).trans (le_add_of_nonneg_right (by positivity))
    linarith only [h₁,h₂,h₃,mul_nonneg hε hT,
      mul_le_mul_of_nonneg_left (abs_le.mp (hA i hi)).1 (sub_nonneg.mpr h'.le)]
  · rw [hn,mul_zero,mul_zero,zero_add]
    positivity
  have he := (hr i hi b hb (hz i hi hn.ne') (hm i hi hn)).1
  linarith only [mul_le_mul_of_nonneg_right he hn.le,
    mul_le_mul_of_nonneg_left (abs_le.mp hu).2 hε,ho]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n N : ℕ} {J : Fin (n+1) → E} {u : Fin (n+1) → ℝ} {p : ℕ → E}

def FlowRatio (p : ℕ → E) (J : Fin (n+1) → E) (u : Fin (n+1) → ℝ) (K : ℝ) : Prop :=
  let G := gaps (sites Fin.val u)
  let P := fun q : ℕ × ℕ => flow Fin.val J u q.1
  ∀ i ∈ G, ∀ j ∈ G, ⟪P i,chord p i⟫ < 0 → 0 < ⟪P j,chord p j⟫ →
    ‖chord p i‖ < ‖chord p j‖ → ‖P i‖ ≤ K*‖P j‖

theorem FlowRatio.affordable (h : FlowRatio p J u K) (hK : 0 ≤ K) (hn : net J u = 0)
    (hs : size u ≤ N) : Affordable p J u ((K+1)*(N:ℝ)^2) := by
  unfold Affordable
  intro G d A C ε hc hε r hb hr
  let w (i : ℕ × ℕ) := ‖flow Fin.val J u i.1‖
  let T := cost (fun i => ‖p (i+1)-p i‖) n Fin.val J u
  have hT : 0 ≤ T := sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hs' : (∑ i ∈ G, w i*d i) ≤ T := by
    refine le_trans ?_ (gap_cost hn p)
    exact sum_le_sum fun _ _ => (mul_comm _ _).le
  have ht (i) (hi : i ∈ G) : w i*d i ≤ T :=
    (single_le_sum (f := fun j => w j*d j) (fun _ _ =>
      mul_nonneg (norm_nonneg _) (norm_nonneg _)) hi).trans hs'
  have hcard : (G.card:ℝ) ≤ (N:ℝ)^2 := by exact_mod_cast gaps_card_le_sq Fin.val hs
  by_cases hpos : ∃ j ∈ G, 0 < A j
  · obtain ⟨j,hj,hj'⟩ := hpos
    obtain ⟨b,hb',hm⟩ := (G.filter fun i => 0 < A i).exists_max_image d
      ⟨j,mem_filter.mpr ⟨hj,hj'⟩⟩
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hb'
    have hp := ratio_bound hε hK hT (fun _ _ => norm_nonneg _)
      (fun _ _ => norm_nonneg _) (fun i _ => abs_real_inner_le_norm _ _) ht h hr
      h₁ h₂ (fun i hi hh => hm i (mem_filter.mpr ⟨hi,hh⟩))
    refine ⟨r b,hb b h₁,?_⟩
    rw [mul_sum]
    have hu := sum_le_sum (s := G) hp
    rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hu
    exact hu.trans (add_le_add le_rfl (by
      change _ ≤ (K+1)*(N:ℝ)^2*ε*T
      linarith only [mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ (K+1)*ε*T)]))
  refine ⟨C,right_mem_Icc.mpr hc,?_⟩
  rw [mul_sum]
  refine le_trans (sum_le_sum fun i hi => mul_le_mul_of_nonpos_right (hb i hi).2
    (not_lt.mp fun he => hpos ⟨i,hi,he⟩)) ?_
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) hT)

end UniqueCFT.Rigidity.Velocity.Circuit
end
