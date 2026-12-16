module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitOpposedCut
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitGlobal
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitTest
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitSummation
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The edge-normalized rates already have a positive lower bound.
After summation, the only scale correction is the weighted difference
between a short backward packet and a longer forward one. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℕ → E} {l b a : ℕ → ℝ} {F : E → ℝ} {m n : ℕ}
    {w : Fin (n+1) → ℝ} {z : Fin m → Fin (n+1) → ℝ} {ε : ℝ}

def rateFloor (p : ℕ → E) (q : ℕ × ℕ) :=
  max 1 (logRate (p q.1) (p q.2))

theorem rateFloor_apply {x y : E} (hx : ‖x‖ ≤ 1/4) (hy : ‖y‖ ≤ 1/4) :
    max 1 (logRate x y) • (y-x) = logRate x y • (y-x) := by
  by_cases hz : y-x = 0
  · rw [hz,smul_zero,smul_zero]
  let d := max ‖x‖ ‖y‖
  have hd : d ≤ 1/4 := max_le hx hy
  have hp : 0 < ‖y-x‖ := norm_pos_iff.mpr hz
  have hl : ‖y-x‖ ≤ 2*d := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (le_max_right _ _) (le_max_left _ _))
  have hr : 0 < d := by linarith only [hp,hl]
  have hd' : ‖y-x‖^2 ≤ d := by
    nlinarith only [pow_le_pow_left₀ hp.le hl 2,mul_le_mul_of_nonneg_left hd hr.le]
  have hm := Real.log_le_log (pow_pos hp 2) hd'
  rw [Real.log_pow,Nat.cast_ofNat] at hm
  have hk : 1 ≤ logRate x y := by
    rw [logRate,←mul_div_assoc,le_div_iff_of_neg (Real.log_neg hr (by linarith only [hd])),
      one_mul]
    exact hm
  rw [max_eq_right hk]

variable [FiniteDimensional ℝ E]

theorem EdgeFits.rate_bill (h : EdgeFits F 3 ε p w logRate)
    (hε : 0 ≤ ε) (hp : ∀ i ≤ n, ‖p i‖ ≤ 1/4)
    (hb : ∀ i, 0 ≤ b i) (ha : ∀ i, 0 ≤ a i) (hw : ∀ i, 0 ≤ w i)
    (hJ : net (fun i : Fin (n+1) => current F p l b a i) w = 0) :
    let J := fun i : Fin (n+1) => current F p l b a i
    charge p J w (rateFloor p) +
      ((∑ i, w i * (a i * ‖p i‖^2)) -
        3 * (∑ i, w i * (‖p i‖ * ‖force F p l b a i‖))) ≤
      ε * cost (fun i => ‖p (i+1)-p i‖) n Fin.val J w := by
  intro J
  obtain ⟨U,hU,hfit⟩ := h
  let V := fun i => if hi : i < n+1 then U ⟨i,hi⟩ else 0
  have he (i : Fin (n+1)) : V i = U i := dite_eq_left i.isLt
  have hv : ∀ i ∈ sites Fin.val w, V i ∈ body F 3 (p i) := by
    rintro _ hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rw [he]
    exact hU _ (mem_filter.mp hj).2
  have hs (q) (hq : q ∈ gaps (sites Fin.val w)) :
      ‖chord V q - rateFloor p q • chord p q‖ ≤ ε*‖chord p q‖ := by
    obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp hq).1
    obtain ⟨i,hi,hi'⟩ := mem_image.mp hi
    obtain ⟨j,hj,hj'⟩ := mem_image.mp hj
    rw [chord,chord,rateFloor,← hi',← hj',he,he,
      rateFloor_apply (hp _ (Nat.le_of_lt_succ i.isLt)) (hp _ (Nat.le_of_lt_succ j.isLt))]
    exact hfit _ _ (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have h₁ := packet_vertex (l := l) hw hb ha (by norm_num : (1:ℝ) ≤ 3) hv
  rw [gap_sum hJ V] at h₁
  have h₂ := (gap_error hJ p V (rateFloor p) hε hs).1
  unfold charge J
  simp only [chord] at h₂ ⊢
  linarith only [h₁,h₂]

theorem opposed_total (hε : 0 ≤ ε) (hp : ∀ i ≤ n, ‖p i‖ ≤ 1/4)
    (hb : ∀ i, 0 ≤ b i) (ha : ∀ i, 0 ≤ a i) (hl : ∀ i, 0 ≤ l i)
    (hw : ∀ j i, 0 ≤ z j i) (hz : ∀ i, ∑ j, z j i = 1)
    (hJ : ∀ j, net (fun i : Fin (n+1) => current F p l b a i) (z j) = 0)
    (he : ∀ j, EdgeFits F 3 ε p (z j) logRate) :
    let J := fun i : Fin (n+1) => current F p l b a i
    (∑ i ∈ range n, l i * ‖p (i+1)-p i‖^2) +
      (∑ i ∈ range (n+1), a i * ‖p i‖^2) ≤
      3 * (∑ i ∈ range (n+1), ‖p i‖ * ‖force F p l b a i‖) +
      ε * (∑ j, cost (fun i => ‖p (i+1)-p i‖) n Fin.val J (z j)) +
      cutLoss p J z (fun _ q => -rateFloor p q) := by
  intro J
  have hc := sum_le_sum (s := univ) fun j _ =>
    (he j).rate_bill hε hp hb ha (hw j) (hJ j)
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,
    full_sum hz (fun i => a i*‖p i‖^2),
    full_sum hz (fun i => ‖p i‖*‖force F p l b a i‖)] at hc
  have hf (i : ℕ) (hi : i < n) : flow Fin.val J 1 i = l i • (p (i+1)-p i) :=
    (flow_path (current F p l b a) hi.le).trans (current_sum _ _ _ _ _ _)
  have hd := opposed_log_charge p hz hJ hf hl (fun _ q => -rateFloor p q) (-1)
    (fun _ _ _ => neg_le_neg (le_max_left _ _))
  simp only [charge,neg_mul,sum_neg_distrib,one_mul] at hd
  simp only [charge] at hc
  unfold J
  linarith only [hc,hd]

end UniqueCFT.Rigidity.Velocity.Circuit
end
