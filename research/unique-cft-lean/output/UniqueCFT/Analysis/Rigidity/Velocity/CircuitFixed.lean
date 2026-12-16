module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitFits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Restrict a fixed sample estimate to the occupied vertices of any
packet. The rate function is common to all packets in the same region. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Set Finset
open scoped Classical RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {ε δ : ℝ} {p : ℕ → E} {N n : ℕ} {S : Set E} {k : ℝ → ℝ}

private theorem twice_body {x u : E} (he : δ ≤ 1/2)
    (hd : 0 ≤ fderiv ℝ F x u) (hu : ‖u-x‖ ≤ δ*‖x‖) :
    (2:ℝ) • u ∈ body F 3 x := by
  have ht := hu.trans (mul_le_mul_of_nonneg_right he (norm_nonneg x))
  have hi := (abs_real_inner_le_norm x _).trans
    (mul_le_mul_of_nonneg_left ht (norm_nonneg x))
  rw [inner_sub_right,real_inner_self_eq_norm_sq] at hi
  refine ⟨?_,?_,?_⟩
  · rw [norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith only [norm_sub_norm_le u x,ht]
  · rw [real_inner_smul_right]
    linarith only [(abs_le.mp hi).1]
  rw [map_smul,smul_eq_mul]
  exact mul_nonneg (by norm_num) hd

def EdgeFits (F : E → ℝ) (C ε : ℝ) (p : ℕ → E) (w : Fin (n+1) → ℝ) (k : E → E → ℝ) : Prop :=
  ∃ U : Fin (n+1) → E, (∀ i, w i ≠ 0 → U i ∈ body F C (p i)) ∧
    ∀ i j, w i ≠ 0 → w j ≠ 0 →
      ‖(U j-U i)-k (p i) (p j) • (p j-p i)‖ ≤ ε*‖p j-p i‖

theorem fixed_edge_fits {K : E → E → ℝ} (he : δ ≤ 1/2) (hε : 2*δ ≤ ε)
    (h : ∀ q : Fin N → E, (∀ i, q i ∈ S) → ∃ U : Fin N → E,
      (∀ i, 0 ≤ fderiv ℝ F (q i) (U i)) ∧ (∀ i, ‖U i-q i‖ ≤ δ*‖q i‖) ∧
      ∀ i j, ‖U j-U i-K (q i) (q j) • (q j-q i)‖ ≤ δ*‖q j-q i‖)
    (hp : ∀ i ≤ n, p i ∈ S) {w : Fin (n+1) → ℝ} (hw : size w ≤ N) :
    EdgeFits F 3 ε p w (fun x y => 2*K x y) := by
  let s := univ.filter (fun i => w i ≠ 0)
  obtain ⟨e⟩ : Nonempty (↥s ↪ Fin N) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe,Fintype.card_fin]
      using (show s.card ≤ N from hw))
  let y : Fin N → S := Function.extend e
    (fun i => ⟨p i.val, hp i.val (Nat.le_of_lt_succ i.val.isLt)⟩)
    (fun _ => ⟨p 0,hp 0 (Nat.zero_le _)⟩)
  let q := fun j => (y j).val
  have hq (i : Fin (n+1)) (hi : i ∈ s) : q (e ⟨i,hi⟩) = p i := by
    unfold q y
    rw [e.injective.extend_apply]
  obtain ⟨U,hd,hu,hk⟩ := h q (fun j => (y j).property)
  let W := fun i => if hi : i ∈ s then U (e ⟨i,hi⟩) else 0
  have hW (i : Fin (n+1)) (hi : i ∈ s) : U (e ⟨i,hi⟩) = W i := by simp only [W,dite_eq_left hi]
  have hs (i : Fin (n+1)) (hi : w i ≠ 0) : i ∈ s := mem_filter.mpr ⟨mem_univ _,hi⟩
  refine ⟨fun i => (2:ℝ) • W i,fun i hi => ?_,fun i j hi hj => ?_⟩
  · change (2:ℝ) • W i ∈ body F 3 (p i)
    rw [← hW i (hs i hi),← hq i (hs i hi)]
    exact twice_body he (hd _) (hu _)
  have hh := hk (e ⟨i,hs i hi⟩) (e ⟨j,hs j hj⟩)
  rw [hW,hW,hq,hq] at hh
  rw [← smul_sub,mul_smul,← smul_sub,norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hε (norm_nonneg _))

theorem fixed_fits (he : δ ≤ 1/2) (hε : 2*δ ≤ ε)
    (h : ∀ q : Fin N → E, (∀ i, q i ∈ S) → ∃ U : Fin N → E,
      (∀ i, 0 ≤ fderiv ℝ F (q i) (U i)) ∧ (∀ i, ‖U i-q i‖ ≤ δ*‖q i‖) ∧
      ∀ i j, ‖U j-U i-k ‖q j-q i‖ • (q j-q i)‖ ≤ δ*‖q j-q i‖)
    (hp : ∀ i ≤ n, p i ∈ S) {w : Fin (n+1) → ℝ} (hw : size w ≤ N) :
    Fits F 3 ε p w (fun d => 2*k d) :=
  fixed_edge_fits (K := fun x y => k ‖y-x‖) he hε h hp hw

end UniqueCFT.Rigidity.Velocity.Circuit
end
