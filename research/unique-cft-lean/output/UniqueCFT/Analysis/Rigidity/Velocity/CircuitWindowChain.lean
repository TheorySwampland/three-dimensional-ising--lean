module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitWindowBill
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A test for every segment of controlled radius gives a global
test on a path. At the endpoints the velocities may vary in balls
whose radii are proportional to the scale chosen for that path. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped RealInnerProductSpace Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n a b : ℕ} {p A : ℕ → E} {l : ℕ → ℝ} {C R ε D : ℝ} {F : E → ℝ}

def WindowTest (F : E → ℝ) (p : ℕ → E) (l : ℕ → ℝ) (n : ℕ) (A : ℕ → E)
    (C R ε D : ℝ) : Prop :=
  ∀ a b, a < b → b ≤ n → (∀ i ∈ Ico a b, ‖p i-p a‖ ≤ 3*R) →
    ∃ V : ℕ → E, (∀ i ∈ Icc a b, V i ∈ body F C (p i)) ∧
      ‖V a-A a‖ ≤ ε*R ∧ ‖V b-A b‖ ≤ ε*R ∧
      segmentBill p l n a b V ≤ D*(∑ i ∈ Ico a b, l i*‖p (i+1)-p i‖^2)

omit [InnerProductSpace ℝ E] in
theorem span_chord (p : ℕ → E) (hab : a ≤ b) :
    ‖p b-p a‖ ≤ span (fun i => ‖p (i+1)-p i‖) a b := by
  have he : ∑ i ∈ Ico a b, (p (i+1)-p i) = p b-p a := by
    rw [sum_Ico_eq_sub _ hab,sum_range_sub p,sum_range_sub p,sub_sub_sub_cancel_right]
  rw [←he]
  exact norm_sum_le _ _

theorem WindowTest.global (h : WindowTest F p l n A C R ε D)
    (hn : 0 < n) (hl : ∀ i, 0 ≤ l i) (hR : 0 < R) (he : 0 ≤ ε) :
    ∃ V : ℕ → E, (∀ i ≤ n, V i ∈ body F C (p i)) ∧
      segmentBill p l n 0 n V ≤ (D+2*ε)*(∑ i ∈ range n, l i*‖p (i+1)-p i‖^2) := by
  let d := fun i => ‖p (i+1)-p i‖
  let w := fun i => l i*d i
  let g := fun i => D*(l i*d i^2)
  have hd (i) : 0 ≤ d i := norm_nonneg _
  obtain ⟨m,t,ht,ht₀,htn,hs,hb⟩ := windows hd (w := w)
    (fun i => mul_nonneg (hl i) (hd i)) hR hn
  have h' (j : ℕ) (hj : j ≤ m) :
      ∃ V : ℕ → E, (∀ i ∈ Icc (t j) (t (j+1)), V i ∈ body F C (p i)) ∧
        ‖V (t j)-A (t j)‖ ≤ ε*R ∧ ‖V (t (j+1))-A (t (j+1))‖ ≤ ε*R ∧
        segmentBill p l n (t j) (t (j+1)) V ≤ D*(∑ i ∈ Ico (t j) (t (j+1)), l i*d i^2) := by
    refine h _ _ (ht (Nat.lt_succ_self _)) ((ht.monotone (Nat.succ_le_succ hj)).trans_eq htn) ?_
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
    exact (span_chord p h₁).trans ((span_mono (fun i _ => hd i) (le_refl _)
      (le_refl (t j)) (by omega)).trans (hs j hj))
  choose! W hW hA hB hg using h'
  have h₁ (j : ℕ) (hj : j ≤ m) :
      segmentBill p l n (t j) (t (j+1)) (W j) ≤ span g (t j) (t (j+1)) := by
    rw [span]
    simpa only [g,mul_sum] using hg j hj
  have h₂ (j : ℕ) (hj : j < m) :
      ‖W j (t (j+1))-W (j+1) (t (j+1))‖ ≤ 2*(ε*R) :=
    cut_shared (hB j hj.le) (hA (j+1) hj)
  obtain ⟨V,hV,_,hv⟩ := splice_chain ht htn.le hl hW h₁ h₂
  rw [ht₀,htn] at hV hv
  refine ⟨V,fun i hi => hV i (mem_Icc.mpr ⟨Nat.zero_le _,hi⟩),hv.trans ?_⟩
  have hw (j : ℕ) : l (t (j+1)-1)*‖p (t (j+1))-p (t (j+1)-1)‖ = w (t (j+1)-1) := by
    have hj := ht (Nat.succ_pos j)
    rw [ht₀] at hj
    unfold w d
    rw [Nat.sub_add_cancel hj]
  have hw' (i : ℕ) : d i*w i = l i*d i^2 := by unfold w; ring
  simp_rw [hw]
  simp_rw [hw'] at hb
  rw [span,Nat.Ico_zero_eq_range]
  change (∑ i ∈ range n, D*(l i*d i^2)) + _ ≤ (D+2*ε)*∑ i ∈ range n, l i*d i^2
  rw [←mul_sum,add_mul,←mul_assoc 2 ε R,mul_assoc (2*ε)]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hb (by positivity)) _

end UniqueCFT.Rigidity.Velocity.Circuit
end
