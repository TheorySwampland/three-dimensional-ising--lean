module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitGlobal
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitTest
import Mathlib.Tactic.Abel

/-! Ordered parcel work with a rate depending on the two endpoints.
The estimate can be summed over a decomposition even when the vertex
velocities are chosen separately in each packet. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    {n : ℕ} {J : Fin (n+1) → E} {w : Fin (n+1) → ℝ}
    {p : ℕ → E} {F : E → ℝ} {C ε : ℝ} {k : E → E → ℝ}

def edgeAmount (B : OrthonormalBasis ι ℝ E) (p : ℕ → E)
    (J : Fin (n+1) → E) (w : Fin (n+1) → ℝ) (k : E → E → ℝ) : ℝ :=
  ∑ r, ∑ i, ∑ j, parcel J w (B r) i j * k (p i) (p j) * ⟪B r,p j-p i⟫

theorem edge_amount_estimate (B : OrthonormalBasis ι ℝ E) (hJ : net J w = 0)
    (hε : 0 ≤ ε) (U : Fin (n+1) → E)
    (hU : ∀ i j, w i ≠ 0 → w j ≠ 0 →
      ‖(U j-U i)-k (p i) (p j) • (p j-p i)‖ ≤ ε*‖p j-p i‖) :
    |edgeAmount B p J w k + ∑ i, w i * ⟪J i,U i⟫| ≤
      ε * Real.sqrt (Fintype.card ι) * cost (fun i => ‖p (i+1)-p i‖) n Fin.val J w := by
  rw [edgeAmount,←parcel_work B hJ U,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (parcel_total B p hJ) hε)
  simp only [←sum_add_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rcases (parcel_nonneg J w (B r) i j).eq_or_lt with he|he
  · simp [← he]
  obtain ⟨hi,hj⟩ := parcel_active he
  have hb := (abs_real_inner_le_norm (B r) _).trans
    (mul_le_mul_of_nonneg_left (hU i j hi hj) (norm_nonneg _))
  rw [B.orthonormal.1 r,one_mul] at hb
  rw [mul_assoc,←mul_add,←real_inner_smul_right,←inner_add_right,
    show k (p i) (p j) • (p j-p i) + (U i-U j) =
      -((U j-U i)-k (p i) (p j) • (p j-p i)) by abel,
    inner_neg_right,abs_mul,abs_of_pos he,abs_neg,norm_sub_rev (p i),mul_left_comm ε]
  exact mul_le_mul_of_nonneg_left hb he.le

variable [FiniteDimensional ℝ E] {l b a : ℕ → ℝ}

theorem EdgeFits.current_le (h : EdgeFits F C ε p w k) (B : OrthonormalBasis ι ℝ E)
    (hb : ∀ i, 0 ≤ b i) (ha : ∀ i, 0 ≤ a i) (hw : ∀ i, 0 ≤ w i)
    (hJ : net (fun i : Fin (n+1) => current F p l b a i) w = 0)
    (hC : 1 ≤ C) (hε : 0 ≤ ε) :
    let J := fun i : Fin (n+1) => current F p l b a i
    edgeAmount B p J w k + ∑ i, w i * (a i * ‖p i‖^2 - C * (‖p i‖ * ‖force F p l b a i‖)) ≤
      ε * Real.sqrt (Fintype.card ι) * cost (fun i => ‖p (i+1)-p i‖) n Fin.val J w := by
  intro J
  obtain ⟨U,hU,hh⟩ := h
  refine le_trans ?_ (abs_le.mp (edge_amount_estimate B hJ hε U hh)).2
  refine add_le_add le_rfl ?_
  let V := fun i : ℕ => if hi : i < n+1 then U ⟨i,hi⟩ else 0
  have he (i : Fin (n+1)) : V i = U i := dite_eq_left i.isLt
  have hv : ∀ i ∈ sites Fin.val w, V i ∈ body F C (p i) := by
    rintro _ hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rw [he]
    exact hU _ (mem_filter.mp hj).2
  have ht := packet_vertex (l := l) hw hb ha hC hv
  simp only [mul_sub,sum_sub_distrib,mul_left_comm (w _) C,←mul_sum]
  simpa only [real_inner_smul_left,he] using ht

theorem sum_edge_current_le (B : OrthonormalBasis ι ℝ E) {m : ℕ}
    {u : Fin m → Fin (n+1) → ℝ}
    (hb : ∀ i, 0 ≤ b i) (ha : ∀ i, 0 ≤ a i) (hu : ∀ j i, 0 ≤ u j i)
    (hs : ∀ i, ∑ j, u j i = 1)
    (hJ : ∀ j, net (fun i : Fin (n+1) => current F p l b a i) (u j) = 0)
    (hC : 1 ≤ C) (hε : 0 ≤ ε) (hk : ∀ j, EdgeFits F C ε p (u j) k) :
    let J := fun i : Fin (n+1) => current F p l b a i
    (∑ j, edgeAmount B p J (u j) k) + (∑ i ∈ range (n+1), a i * ‖p i‖^2) -
      C * defect F p l b a n ≤ ε * Real.sqrt (Fintype.card ι) *
        ∑ j, cost (fun i => ‖p (i+1)-p i‖) n Fin.val J (u j) := by
  intro J
  have hh := sum_le_sum (s := univ) fun j _ =>
    (hk j).current_le B hb ha (hu j) (hJ j) hC hε
  rw [sum_add_distrib,←mul_sum] at hh
  rw [add_sub_assoc,defect,mul_sum,←sum_sub_distrib,←Fin.sum_univ_eq_sum_range]
  refine le_trans (le_of_eq (congrArg (_ + ·) ?_)) hh
  rw [sum_comm (s := (univ : Finset (Fin m)))]
  simp only [←sum_mul,hs,one_mul]

end UniqueCFT.Rigidity.Velocity.Circuit
end
