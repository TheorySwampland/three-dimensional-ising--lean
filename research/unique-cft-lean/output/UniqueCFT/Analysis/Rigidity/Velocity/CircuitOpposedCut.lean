module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitOpposed
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitGapTime
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitBasic
import Mathlib.Tactic.Abel

/-! The exact price of using different scales on a cut only involves
packets moving in opposite projected directions through that cut. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical RealInnerProductSpace

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {J : Fin (n+1) → E} {w : Fin (n+1) → ℝ}
    {z : ι → Fin (n+1) → ℝ} {l : ℕ → ℝ} {u : ℝ → ℝ} {C ε : ℝ}

def cutHeight (w : Fin (n+1) → ℝ) (t : ℕ × ℕ → ℝ) (i : ℕ) :=
  ∑ q ∈ gaps (sites Fin.val w), if i ∈ Ico q.1 q.2 then t q else 0

theorem cutHeight_eq {q : ℕ × ℕ} (hq : q ∈ gaps (sites Fin.val w))
    {i : ℕ} (hi : i ∈ Ico q.1 q.2) (t : ℕ × ℕ → ℝ) :
    cutHeight w t i = t q := by
  rw [cutHeight,sum_eq_single_of_mem q hq,ite_eq_left hi]
  exact fun _ hr hne => ite_eq_right (fun hj => hne (gap_unique hr hq hj hi))

theorem charge_cut (h : net J w = 0) (p : ℕ → E) (t : ℕ × ℕ → ℝ) (u : ℝ → ℝ) :
    charge p J w (fun q => u (t q)) =
      ∑ i ∈ range n, u (cutHeight w t i) * ⟪flow Fin.val J w i,p (i+1)-p i⟫ := by
  rw [←gap_telescope (fun i => Nat.le_of_lt_succ i.isLt) h
    (fun i x => u (cutHeight w t i) * ⟪x,p (i+1)-p i⟫) (by simp)]
  refine sum_congr rfl fun q hq => ?_
  have ht : ∑ i ∈ Ico q.1 q.2, (p (i+1)-p i) = chord p q := by
    rw [sum_Ico_eq_sub _ (mem_filter.mp hq).2.1.le,sum_range_sub p,sum_range_sub p,chord]
    abel
  rw [← ht,inner_sum,mul_sum]
  exact sum_congr rfl fun i hi => by rw [cutHeight_eq hq hi]

def cutSigned (p : ℕ → E) (J : Fin (n+1) → E) (z : ι → Fin (n+1) → ℝ)
    (i : ℕ) (j : ι) := ⟪flow Fin.val J (z j) i,p (i+1)-p i⟫

def cutLoss (p : ℕ → E) (J : Fin (n+1) → E) (z : ι → Fin (n+1) → ℝ)
    (t : ι → ℕ × ℕ → ℝ) :=
  ∑ i ∈ range n, opposed (cutSigned p J z i) (fun j => cutHeight (z j) (t j) i)

theorem cutSigned_sum (p : ℕ → E) (hs : ∀ j, ∑ a, z a j = 1) (i : ℕ)
    (he : flow Fin.val J 1 i = l i • (p (i+1)-p i)) :
    ∑ j, cutSigned p J z i j = l i * ‖p (i+1)-p i‖^2 := by
  have hz : ∑ j, z j = 1 := funext fun k => by rw [Finset.sum_apply,hs,Pi.one_apply]
  unfold cutSigned
  rw [← sum_inner,←flow_sum,hz,he,real_inner_smul_left,real_inner_self_eq_norm_sq]

theorem opposed_charge (p : ℕ → E) (hs : ∀ j, ∑ a, z a j = 1) (hn : ∀ j, net J (z j) = 0)
    (he : ∀ i < n, flow Fin.val J 1 i = l i • (p (i+1)-p i))
    (hl : ∀ i, 0 ≤ l i) (hu : Blend u C ε) (hε : 0 ≤ ε) (t : ι → ℕ × ℕ → ℝ) :
    (∑ i ∈ range n, l i * ‖p (i+1)-p i‖^2) ≤
      (∑ j, charge p J (z j) (fun q => u (t j q))) + ε * cutLoss p J z t := by
  simp_rw [fun j => charge_cut (hn j) p (t j) u]
  rw [sum_comm (s := univ),cutLoss,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have hh := cutSigned_sum p hs i (he i (mem_range.mp hi))
  rw [←hh]
  exact opposed_rate hu hε _ (hh.symm ▸ mul_nonneg (hl i) (sq_nonneg _))

theorem opposed_log_charge (p : ℕ → E) (hs : ∀ j, ∑ a, z a j = 1)
    (hn : ∀ j, net J (z j) = 0)
    (he : ∀ i < n, flow Fin.val J 1 i = l i • (p (i+1)-p i))
    (hl : ∀ i, 0 ≤ l i) (t : ι → ℕ × ℕ → ℝ) (T : ℝ)
    (ht : ∀ j q, q ∈ gaps (sites Fin.val (z j)) → t j q ≤ T) :
    (∑ j, charge p J (z j) (t j)) ≤
      T * (∑ i ∈ range n, l i * ‖p (i+1)-p i‖^2) + cutLoss p J z t := by
  have hr (j) : charge p J (z j) (t j) =
      ∑ i ∈ range n, cutHeight (z j) (t j) i * cutSigned p J z i j :=
    charge_cut (hn j) p (t j) id
  simp_rw [hr]
  rw [sum_comm (s := univ),cutLoss,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have hh := cutSigned_sum p hs i (he i (mem_range.mp hi))
  rw [←hh]
  refine opposed_log _ (hh.symm ▸ mul_nonneg (hl i) (sq_nonneg _)) ?_
  intro j hj
  have hf : flow Fin.val J (z j) i ≠ 0 := by
    intro hf
    rw [cutSigned,hf,inner_zero_left] at hj
    exact lt_irrefl _ hj
  obtain ⟨q,hq,hq'⟩ := gap_of_flow (hn j) hf
  rw [cutHeight_eq hq hq']
  exact ht j q hq

end UniqueCFT.Rigidity.Velocity.Circuit
end
