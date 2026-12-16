module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitPrefix
import Mathlib.Tactic.Ring

/-! A nonnegative proper prefix condition permits a different
decreasing rate on each packet. After subtracting the rate at the
longest chord, the remainder has nonnegative work. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical RealInnerProductSpace

variable {ι : Type*}

theorem prefix_sum_nonneg (s : Finset ι) (d a k : ι → ℝ)
    (hk : ∀ i ∈ s, 0 ≤ k i)
    (hm : ∀ i ∈ s, ∀ j ∈ s, d i ≤ d j → k j ≤ k i)
    (hp : ∀ t : ℝ, (∃ i ∈ s, d i = t ∧ 0 < k i) →
      0 ≤ ∑ i ∈ s.filter (fun i => d i ≤ t), a i) :
    0 ≤ ∑ i ∈ s, k i * a i := by
  induction s using Finset.strongInductionOn generalizing k with
  | _ s ih =>
    by_cases hs : ∃ i ∈ s, 0 < k i
    · let S := s.filter fun i => 0 < k i
      have hn : S.Nonempty := by
        obtain ⟨i,hi,hh⟩ := hs
        exact ⟨i,mem_filter.mpr ⟨hi,hh⟩⟩
      obtain ⟨j,hj,hmax⟩ := S.exists_max_image d hn
      obtain ⟨hjs,hjp⟩ := mem_filter.mp hj
      let T := s.filter fun i => d i ≤ d j
      have hT : 0 ≤ ∑ i ∈ T, a i := hp _ ⟨j,hjs,rfl,hjp⟩
      let U := s.filter fun i => d i < d j
      have hU : U ⊂ s := by
        refine ⟨filter_subset _ _,fun h => ?_⟩
        exact (lt_irrefl _ ((mem_filter.mp (h hjs)).2))
      have hr : 0 ≤ ∑ i ∈ U, (k i-k j)*a i := by
        refine ih U hU (fun i => k i-k j) (fun i hi => ?_)
          (fun i hi l hl hil => sub_le_sub (hm i (mem_filter.mp hi).1 l (mem_filter.mp hl).1 hil) le_rfl) ?_
        · exact sub_nonneg.mpr (hm i (mem_filter.mp hi).1 j hjs (mem_filter.mp hi).2.le)
        intro t ht
        obtain ⟨i,hi,hit,_⟩ := ht
        have h₁ : U.filter (fun i => d i ≤ t) = s.filter (fun i => d i ≤ t) := by
          ext l
          simp only [mem_filter,U,and_assoc]
          exact and_congr_right fun _ => ⟨fun h => h.2,fun hl => ⟨lt_of_le_of_lt hl
            (lt_of_le_of_lt hit.ge (mem_filter.mp hi).2),hl⟩⟩
        rw [h₁]
        exact hp _ ⟨i,(mem_filter.mp hi).1,hit,lt_of_lt_of_le hjp
          (hm i (mem_filter.mp hi).1 j hjs (mem_filter.mp hi).2.le)⟩
      have he : (∑ i ∈ s, k i * a i) = k j * (∑ i ∈ T, a i) +
          ∑ i ∈ U, (k i-k j)*a i := by
        rw [mul_sum]
        unfold T U
        rw [sum_filter,sum_filter,←sum_add_distrib]
        refine sum_congr rfl fun i hi => ?_
        rcases lt_trichotomy (d i) (d j) with h|h|h
        · rw [ite_eq_left h.le,ite_eq_left h]; ring
        · rw [ite_eq_left h.le,ite_eq_right (not_lt.mpr h.ge),add_zero]
          exact congrArg (· * a i) ((hm j hjs i hi h.ge).antisymm (hm i hi j hjs h.le))
        have h₀ : k i = 0 := le_antisymm (le_of_not_gt fun h' =>
          h.not_ge (hmax i (mem_filter.mpr ⟨hi,h'⟩))) (hk i hi)
        rw [ite_eq_right h.not_ge,ite_eq_right (not_lt.mpr h.le),h₀,zero_mul,add_zero]
      rw [he]
      exact add_nonneg (mul_nonneg hjp.le hT) hr
    have he : ∀ i ∈ s, k i = 0 :=
      fun i hi => le_antisymm (le_of_not_gt fun h => hs ⟨i,hi,h⟩) (hk i hi)
    exact sum_nonneg fun i hi => by rw [he i hi,zero_mul]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    {p : ℕ → E} {z : ι → ℕ} {v : ι → E} {w : ι → ℝ}
    {C : ℝ} {k : ℝ → ℝ}

def gapWork (p : ℕ → E) (z : ι → ℕ) (v : ι → E) (w : ι → ℝ) (q : ℕ × ℕ) :=
  ⟪flow z v w q.1,p q.2-p q.1⟫

theorem Prefix.normalize (h : Prefix p z v w) (hb : ∀ r, k r ∈ Set.Icc (1:ℝ) C)
    (hm : Antitone k) :
    ∃ c ∈ Set.Icc (1:ℝ) C, c * (∑ q ∈ gaps (sites z w), gapWork p z v w q) ≤
      ∑ q ∈ gaps (sites z w), k ‖p q.2-p q.1‖ * gapWork p z v w q := by
  let d := fun q : ℕ × ℕ => ‖p q.2-p q.1‖
  let s := gaps (sites z w)
  rcases s.eq_empty_or_nonempty with he|hn
  · exact ⟨k 0,hb 0,by simp only [show gaps (sites z w) = ∅ from he,sum_empty,mul_zero,le_refl]⟩
  obtain ⟨j,hj,hmax⟩ := s.exists_max_image d hn
  refine ⟨k (d j),hb _,?_⟩
  rw [mul_sum,←sub_nonneg,←sum_sub_distrib]
  simp only [←sub_mul]
  refine prefix_sum_nonneg s d (gapWork p z v w) (fun q => k (d q)-k (d j))
    (fun i hi => sub_nonneg.mpr (hm (hmax i hi)))
    (fun _ _ _ _ hij => sub_le_sub (hm hij) le_rfl) ?_
  intro t ht
  obtain ⟨i,_,rfl,hi⟩ := ht
  exact h _ ⟨j,hj,lt_of_not_ge fun he => (sub_pos.mp hi).not_ge (hm he)⟩

end UniqueCFT.Rigidity.Velocity.Circuit
end
