module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitRadial
public import UniqueCFT.Analysis.Rigidity.Velocity.Dual
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! It is enough to capture a fixed share of the edge energy by
packets on which the rate comparison is affordable. The other
packets are used only for the separate radial estimate. The weights
can be rescaled, so their column sums need only an upper bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Set Metric Finset
open scoped RealInnerProductSpace

def Share (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Prop :=
  ∃ N : ℕ, ∃ B ≥ (1:ℝ), ∃ K ≥ (0:ℝ), ∀ (F : E → ℝ) (p : ℕ → E) (l b a : ℕ → ℝ)
    (n : ℕ), l n = 0 → (∀ i, 0 ≤ l i) →
    let J := fun i : Fin (n+1) => Velocity.current F p l b a i
    let X := ∑ i ∈ range n, l i*‖p (i+1)-p i‖^2
    ∃ (m : ℕ) (u : Fin m → Fin (n+1) → ℝ),
      (∀ j i, 0 ≤ u j i) ∧ (∀ i, ∑ j, u j i ≤ B) ∧
      (∀ j, size (u j) ≤ N) ∧ (∀ j, net J (u j) = 0) ∧
      (∑ j, cost (fun i => ‖p (i+1)-p i‖) n Fin.val J (u j)) ≤ B*X ∧
      (∀ j, Affordable p J (u j) K) ∧ (∑ j, ∑ i, ⟪u j i • J i,p i⟫) ≤ -X

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → ℝ}

theorem share_sum_le {m n : ℕ} {u : Fin m → Fin (n+1) → ℝ} {B : ℝ}
    (hs : ∀ i, ∑ j, u j i ≤ B) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ j, ∑ i, u j i * f i) ≤ B*(∑ i ∈ range (n+1), f i) := by
  rw [sum_comm,← Fin.sum_univ_eq_sum_range f,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hs i) (hf _)

def EdgeControl (F : E → ℝ) : Prop :=
  ∃ A ≥ (1:ℝ), ∃ r > (0:ℝ), ∀ (p : ℕ → E) (l b a : ℕ → ℝ) (n : ℕ),
    (∀ i ≤ n, p i ∈ closedBall 0 r) → (∀ i, 0 ≤ l i) → l n = 0 →
    (∀ i, 0 ≤ b i) → (∀ i, 0 ≤ a i) →
    (∑ i ∈ range n, l i*‖p (i+1)-p i‖^2) ≤ A*defect F p l b a n

theorem EdgeControl.speed (h : EdgeControl F) (hF : AnalyticAt ℝ F 0)
    (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x) :
    ∃ C ≥ (1:ℝ), ∃ r > (0:ℝ), Chain.Speed (closedBall 0 r) F C := by
  obtain ⟨D,hD,r,hr,hd⟩ := radial_cost hF hz hn
  obtain ⟨A,hA,s,hs,ha⟩ := h
  have h₁ := zero_lt_one.trans_le hA
  have h₂ := zero_lt_one.trans_le hD
  have h₃ : 0 ≤ D*(A+1) := by positivity
  refine ⟨A+D*(A+1),hA.trans (le_add_of_nonneg_right h₃),min r s,lt_min hr hs,?_⟩
  by_contra hbad
  obtain ⟨n,p,l,b,a,hp,hℓ,hl,hb,ha',hx⟩ := dual (by positivity) hbad
  have hu := hd p l b a n
    (fun i hi => closedBall_subset_closedBall (min_le_left _ _) (hp i hi)) hℓ (hl n le_rfl) hb ha'
  have hv := ha p l b a n
    (fun i hi => closedBall_subset_closedBall (min_le_right _ _) (hp i hi)) hℓ (hl n le_rfl) hb ha'
  have he : 0 ≤ (A+D*(A+1))*defect F p l b a n :=
    mul_nonneg (by positivity) defect_nonneg
  change (A+D*(A+1))*defect F p l b a n < _ at hx
  linarith only [he,hx,hu,hv,mul_le_mul_of_nonneg_left hv h₂.le]

theorem Share.edgeControl (h : Share E) (hF : AnalyticAt ℝ F 0)
    (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x) : EdgeControl F := by
  obtain ⟨N,B,hB,K,hK,h⟩ := h
  have hb := zero_lt_one.trans_le hB
  let ε := 1/(2*(K+1)*B)
  have hε : 0 < ε := by unfold ε; positivity
  have he : (K+1)*ε*B = 1/2 := by unfold ε; field_simp
  obtain ⟨C,hC,r,hr,hs⟩ := packet_price hF hz hn N hK hε
  have hc := zero_lt_one.trans_le hC
  refine ⟨2*C*B,one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le one_le_two hC) hB,r,hr,?_⟩
  intro p l b a n hp hℓ hl hb' ha
  obtain ⟨m,u,hu,hfull,hsize,hJ,hcost,hA,hX⟩ := h F p l b a n hl hℓ
  have ht := sum_le_sum (s := univ) fun j _ =>
    hs p l b a n hp hb' ha (u j) (hu j) (hsize j) (hJ j) (hA j)
  have hpos : 0 ≤ ∑ j, (∑ i, u j i * (a i * ‖p i‖^2))/C :=
    sum_nonneg fun j _ => div_nonneg (sum_nonneg fun i _ =>
      mul_nonneg (hu j i) (mul_nonneg (ha _) (sq_nonneg _))) hc.le
  have hu' := hpos.trans ht
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at hu'
  have hh := share_sum_le hfull (fun i => ‖p i‖*‖force F p l b a i‖)
    (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hq := mul_le_mul_of_nonneg_left hcost (by positivity : 0 ≤ (K+1)*ε)
  rw [← mul_assoc,he] at hq
  unfold defect
  linarith only [hu',hX,hq,mul_le_mul_of_nonneg_left hh hc.le]

theorem Share.speed (h : Share E) (hF : AnalyticAt ℝ F 0)
    (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x) :
    ∃ C ≥ (1:ℝ), ∃ r > (0:ℝ), Chain.Speed (closedBall 0 r) F C :=
  (h.edgeControl hF hz hn).speed hF hz hn

end UniqueCFT.Rigidity.Velocity.Circuit
end
