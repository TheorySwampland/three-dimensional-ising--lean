module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitChord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! A Lipschitz estimate restricted to the occupied sites. The
charge stays constant on the cuts between them, so no extension
of the tested field is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {J p V : ℕ → E} {a b n : ℕ} {ε : ℝ}

omit [InnerProductSpace ℝ E] in
private theorem packet_interval (p : ℕ → E) (hab : a ≤ b) :
    ∑ k ∈ Ico a b, (p (k+1)-p k) = p b-p a := by
  rw [sum_Ico_eq_sub _ hab,sum_range_sub p,sum_range_sub p]
  abel

private theorem lip_gap (hab : a ≤ b)
    (hh : ∀ k ∈ Ico a b, through J k = through J a)
    (hε : 0 ≤ ε) (hc : ‖V b-V a‖ ≤ ε*‖p b-p a‖) :
    ⟪through J a,V a⟫ + ε*fare p J a ≤ ⟪through J a,V b⟫ + ε*fare p J b := by
  have he : ‖p b-p a‖*‖through J a‖ ≤ fare p J b-fare p J a := by
    rw [fare,fare,← sum_Ico_eq_sub _ hab,← packet_interval p hab]
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)).trans_eq ?_
    rw [sum_mul]
    exact sum_congr rfl fun k hk => by rw [← hh _ hk]; rfl
  have hg := (abs_real_inner_le_norm (through J a) _).trans
    (mul_le_mul_of_nonneg_left hc (norm_nonneg _))
  rw [inner_sub_right] at hg
  linarith only [(abs_le.mp hg).1,mul_le_mul_of_nonneg_left he hε]

theorem packet_lip {L : ℝ} (hL : 0 ≤ L) (h₀ : (∑ i ∈ range (n+1), J i) = 0)
    {A : ℕ → Prop} (hA : A 0) (hJ : ∀ i ≤ n, ¬A i → J i = 0)
    (hV : ∀ i j, A i → A j → ‖V j-V i‖ ≤ L*‖p j-p i‖) :
    ∑ i ∈ range (n+1), ⟪J i,V i⟫ ≤ L*fare p J n := by
  change through J n = 0 at h₀
  have step (k : ℕ) (hk : k ≤ n) :
      ∃ a ≤ k, A a ∧ (∀ i ∈ Icc a k, through J i = through J a) ∧
        (∑ i ∈ range (k+1), ⟪J i,V i⟫) ≤ ⟪through J a,V a⟫ + L*fare p J a := by
    induction k with
    | zero =>
      refine ⟨0,le_rfl,hA,fun i hi => by rw [Nat.eq_zero_of_le_zero (mem_Icc.mp hi).2],?_⟩
      simp [fare,through]
    | succ k ih =>
      obtain ⟨a,hak,hA',hi,hs⟩ := ih (Nat.le_of_succ_le hk)
      have he : through J (k+1) = through J a + J (k+1) := by
        rw [← hi k (mem_Icc.mpr ⟨hak,le_rfl⟩)]
        exact sum_range_succ J (k+1)
      by_cases hu : A (k+1)
      · refine ⟨k+1,le_rfl,hu,fun i h => by rw [(mem_Icc.mp h).1.antisymm (mem_Icc.mp h).2 |>.symm],?_⟩
        rw [sum_range_succ,he,inner_add_left]
        have ht := lip_gap (Nat.le_succ_of_le hak)
          (fun i h => hi i (mem_Icc.mpr ⟨(mem_Ico.mp h).1,Nat.le_of_lt_succ
            (mem_Ico.mp h).2⟩)) hL (hV a _ hA' hu)
        linarith only [hs,ht]
      have hz := hJ _ hk hu
      refine ⟨a,Nat.le_succ_of_le hak,hA',?_,?_⟩
      · intro i hf
        obtain ⟨hlo,hup⟩ := mem_Icc.mp hf
        rcases hup.eq_or_lt with rfl | hlt
        · rw [he,hz,add_zero]
        exact hi i (mem_Icc.mpr ⟨hlo,Nat.le_of_lt_succ hlt⟩)
      rwa [sum_range_succ,hz,inner_zero_left,add_zero]
  obtain ⟨a,han,_,hi,hs⟩ := step n le_rfl
  rw [← hi n (mem_Icc.mpr ⟨han,le_rfl⟩),h₀,inner_zero_left,zero_add] at hs
  have hle : fare p J a ≤ fare p J n := sum_le_sum_of_subset_of_nonneg (range_mono han)
    (fun _ _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  exact hs.trans (mul_le_mul_of_nonneg_left hle hL)

end UniqueCFT.Rigidity.Velocity.Circuit
end
