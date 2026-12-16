module

public import UniqueCFT.Entropy.Isolated.Mono
public import UniqueCFT.Entropy.WordMotion

/-! The same finite deletion bound in a translated frame. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Isolated

open Geometry.Wedge PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {T A F T' A' F' : ℕ → VonNeumannAlgebra H} {B : ℝ}

theorem Merges.move (h : Merges Ω T A F B) (hΩ : ‖Ω‖ = 1)
    (u : Motion H) (hu : u Ω = Ω)
    (ht : ∀ n, conjugate u (T n) = T' n) (ha : ∀ j, conjugate u (A j) = A' j)
    (hf : ∀ j, conjugate u (F j) = F' j) : Merges Ω T' A' F' B := by
  refine ⟨by rw [← ht,← ha,h.first],h.nonneg,fun j => ?_,?_⟩
  · rw [← hf]
    exact (h.factor j).conjugate u
  intro n hn
  obtain ⟨D,L,R,h₁,h₂,h₃,hl,hr,hd,hd',he,hx,hy⟩ := h.split n hn
  refine ⟨conjugate u D,conjugate u L,conjugate u R,?_,?_,?_,?_,?_,
    hd.conjugate u,hd'.conjugate u,he.conjugate u,?_,?_⟩
  · rw [← ht,h₁,conjugate_join]
  · rw [← ha,h₂,conjugate_join]
  · rw [← ht,h₃,conjugate_join,conjugate_join]
  · intro j hj
    rw [← hf]
    exact conjugate_mono _ (hl j hj)
  · rw [← hf]
    exact conjugate_mono _ hr
  · simpa only [hu] using spatial_test_conjugate u hx
  · have hv := chargeAt_conjugate u hΩ D (join D L) R
    rw [hu,conjugate_join] at hv
    exact hv.trans_le hy

end UniqueCFT.Entropy.Isolated
end
