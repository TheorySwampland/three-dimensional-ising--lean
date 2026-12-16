module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitLogSpeed
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitSpanWork
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A budget measured entirely in the path parameter. Each packet
is charged only at its interior sites. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset Set Metric
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → ℝ} {ε : ℝ}

def SpanCurrent (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Prop :=
  ∃ N : ℕ, ∃ B ≥ (0:ℝ), ∀ (F : E → ℝ) (p : ℕ → E) (l b a : ℕ → ℝ) (n : ℕ),
    l n = 0 → (∀ i, 0 ≤ l i) →
    let J := fun i : Fin (n+1) => current F p l b a i
    ∃ (m : ℕ) (u α : Fin m → Fin (n+1) → ℝ),
      (∀ j i, 0 ≤ u j i) ∧ (∀ i, ∑ j, u j i = 1) ∧ (∀ j, size (u j) ≤ N) ∧
      (∀ j, net J (u j) = 0) ∧ (∀ j i, 0 ≤ α j i) ∧
      (∀ j, (∑ i, u j i * ⟪J i,p i⟫) = -(∑ i, u j i * α j i)) ∧
      (∑ j, (3 * cost (fun i => ‖p (i+1)-p i‖) n Fin.val J (u j) + spanPrice p J (u j) (α j))) ≤ B * ∑ i ∈ range n, l i * ‖p (i+1)-p i‖^2

theorem span_packet (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (N : ℕ) (hε : 0 < ε) :
    ∃ C ≥ (1:ℝ), ∃ r > (0:ℝ), ∀ (p : ℕ → E) (l b a : ℕ → ℝ) (n : ℕ),
      (∀ i ≤ n, p i ∈ closedBall 0 r) → (∀ i, 0 ≤ b i) → (∀ i, 0 ≤ a i) →
      let J := fun i : Fin (n+1) => current F p l b a i
      ∀ (w α : Fin (n+1) → ℝ), (∀ i, 0 ≤ w i) → (∀ i, 0 ≤ α i) →
      size w ≤ N → net J w = 0 → (∑ i, w i * ⟪J i,p i⟫) = -(∑ i, w i * α i) →
      (∑ i, w i*(a i*‖p i‖^2)) - C*(∑ i, w i*(‖p i‖*‖force F p l b a i‖)) ≤
        (∑ i, ⟪w i • J i,p i⟫) + ε * (3 * cost (fun i => ‖p (i+1)-p i‖) n Fin.val J w + spanPrice p J w α) := by
  obtain ⟨C,hC,r,hr,hs⟩ := log_sample hF hz hn N hε
  refine ⟨C,hC,r,hr,?_⟩
  intro p l b a n hp hb ha J w α hw hα hsize hnet hm
  have hx (i : ℕ) (hi : i ∈ sites Fin.val w) : p i ∈ closedBall 0 r := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact hp j (Nat.le_of_lt_succ j.isLt)
  obtain ⟨V,f,hV,hf,he⟩ := hs p _ ((card_sites_le _ _).trans hsize) hx
  exact (packet_vertex (l := l) hw hb ha hC hV).trans
    (span_work hw hα hnet hm hε.le hf he)

theorem SpanCurrent.speed (h : SpanCurrent E) (hF : AnalyticAt ℝ F 0)
    (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x) :
    ∃ C ≥ (1:ℝ), ∃ r > (0:ℝ), Chain.Speed (closedBall 0 r) F C := by
  obtain ⟨N,B,hB,hh⟩ := h
  let ε := 1/(2*(B+1))
  have hε : 0 < ε := by unfold ε; positivity
  have ht : ε * B ≤ 1/2 := by unfold ε; field_simp; linarith
  obtain ⟨C,hC,r,hr,hs⟩ := span_packet hF hz hn N hε
  refine ⟨C,hC,r,hr,?_⟩
  by_contra hd
  obtain ⟨n,p,l,b,a,hp,hℓ,hl,hb,ha,hbad⟩ := dual (zero_le_one.trans hC) hd
  obtain ⟨m,u,α,hu,hfull,hsize,hnet,hα,hm,hcost⟩ :=
    hh F p l b a n (hl n le_rfl) hℓ
  have hpacket := hs p l b a n hp hb ha
  have hv := sum_le_sum (s := univ) fun j _ =>
    hpacket (u j) (α j) (hu j) (hα j) (hsize j) (hnet j) (hm j)
  rw [sum_sub_distrib,← mul_sum,sum_add_distrib,← mul_sum,
    full_sum hfull (fun i => a i*‖p i‖^2),
    full_sum hfull (fun i => ‖p i‖*‖force F p l b a i‖),
    full_price (F := F) (p := p) (b := b) (a := a) (hl n le_rfl) hfull] at hv
  have h₀ : 0 ≤ ∑ i ∈ range n, l i * ‖p (i+1)-p i‖^2 :=
    sum_nonneg fun i _ => mul_nonneg (hℓ i) (sq_nonneg _)
  have h₁ : 0 ≤ ∑ i ∈ range (n+1), a i * ‖p i‖^2 :=
    sum_nonneg fun i _ => mul_nonneg (ha i) (sq_nonneg _)
  exact hbad.not_ge (by linarith only [hv,h₁,mul_le_mul_of_nonneg_left hcost hε.le,
    mul_le_mul_of_nonneg_right ht h₀])

end UniqueCFT.Rigidity.Velocity.Circuit
end
