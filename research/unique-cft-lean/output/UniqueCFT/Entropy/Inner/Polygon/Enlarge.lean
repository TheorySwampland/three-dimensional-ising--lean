module

public import UniqueCFT.Entropy.SweepSample
import Mathlib.Tactic.Linarith

/-! A finite two-wing information bound remains valid after shortening
the wings and moving any part of either wing to the common condition.
All averages use exactly the same cell and rotation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon

open MeasureTheory Set Filter Metric
open scoped Topology



variable {S : Finset Site → ℝ} {A B P Q : Set ℂ}

/-- Conditional information with the intersection as common region. -/
def wingGap (S : Finset Site → ℝ) (P Q : Set ℂ) :=
  average S P + average S Q - average S (P ∩ Q) - average S (P ∪ Q)

theorem wingGap_le (h : Submodular S) (ha : Window A) (hb : Window B)
    (hp : Window P) (hq : Window Q) (hp' : P ⊆ A ∪ B) (hq' : Q ⊆ A ∪ B)
    (hl : P ∩ B ⊆ Q) (hr : Q ∩ A ⊆ P) (hc : A ∩ B ⊆ P) :
    wingGap S P Q ≤ wingGap S A B := by
  let R := P ∩ Q
  have h₁ := average_submodular h (ha.union hp) (hp.union hq)
  have h₂ := average_submodular h (hb.union hq) (ha.union (hp.union hq))
  have h₃ := average_submodular h ha (hp.inter hq)
  have h₄ := average_submodular h hb (hp.inter hq)
  have h₅ := average_submodular h (ha.inter (hp.inter hq)) (hb.inter (hp.inter hq))
  simp only [subset_def,mem_union,mem_inter_iff] at hp' hq' hl hr hc
  rw [show (A ∪ P) ∩ (P ∪ Q) = P by ext z; simp only [mem_inter_iff,mem_union]; grind,
    show A ∪ P ∪ (P ∪ Q) = A ∪ (P ∪ Q) by ext z; simp only [mem_union]; grind] at h₁
  rw [show (B ∪ Q) ∩ (A ∪ (P ∪ Q)) = Q by ext z; simp only [mem_inter_iff,mem_union]; grind,
    show B ∪ Q ∪ (A ∪ (P ∪ Q)) = A ∪ B by ext z; simp only [mem_union]; grind] at h₂
  rw [show A ∪ (P ∩ Q) = A ∪ P by ext z; simp only [mem_inter_iff,mem_union]; grind] at h₃
  rw [show B ∪ (P ∩ Q) = B ∪ Q by ext z; simp only [mem_inter_iff,mem_union]; grind] at h₄
  rw [show A ∩ R ∩ (B ∩ R) = A ∩ B by ext z; simp only [R,mem_inter_iff]; grind,
    show A ∩ R ∪ B ∩ R = P ∩ Q by ext z; simp only [R,mem_inter_iff,mem_union]; grind] at h₅
  unfold wingGap
  linarith only [h₁,h₂,h₃,h₄,h₅]


end UniqueCFT.Entropy.Sweep.Inner.Polygon
end
