module

public import UniqueCFT.Conformal.Diamond.Graph
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel

/-! Weak commutators telescope in a vacuum word. The left vectors carry
the fields in reverse order. Skew symmetry is needed on the joint graph
closure only, where it follows from unitarity by taking limits. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open Filter
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {M : ModularAction E} {D : Set E} {H : E → E} {η ξ : E} {n : ℕ}

/-- The skew generator has vanishing pair with the vacuum. -/
theorem ModularAction.DifferentiableVector.vacuum (h : M.DifferentiableVector ξ) :
    ⟪M.J ξ, M.Ω⟫_ℂ = 0 := by
  have hd := HasDerivAt.inner ℂ h (hasDerivAt_const (0 : ℝ) M.Ω)
  have he : (fun t => ⟪M.V t ξ, M.Ω⟫_ℂ) = fun _ => ⟪ξ, M.Ω⟫_ℂ := by
    funext t
    simpa only [M.vacuum] using M.isometry t ξ M.Ω
  rw [he, inner_zero_right, zero_add] at hd
  exact hd.unique (hasDerivAt_const _ _)

/-- Skew symmetry before approximation. -/
theorem ModularAction.DifferentiableVector.skew (hη : M.DifferentiableVector η)
    (hξ : M.DifferentiableVector ξ) :
    ⟪η, M.J ξ⟫_ℂ = -⟪M.J η, ξ⟫_ℂ := by
  have hd := HasDerivAt.inner ℂ hη hξ
  simp only [M.isometry, M.at_zero] at hd
  exact eq_neg_of_add_eq_zero_left (hd.unique (hasDerivAt_const _ _))

theorem ModularAction.GraphApprox.vacuum (h : M.GraphApprox H D ξ) :
    ⟪M.J ξ, M.Ω⟫_ℂ = 0 := by
  obtain ⟨_, x, hx, _, ht, _⟩ := h
  exact tendsto_nhds_unique (ht.inner (𝕜 := ℂ) tendsto_const_nhds)
    (tendsto_const_nhds.congr fun j => (hx j).1.1.vacuum.symm)

theorem ModularAction.GraphApprox.skew (hη : M.GraphApprox H D η)
    (hξ : M.GraphApprox H D ξ) :
    ⟪η, M.J ξ⟫_ℂ = -⟪M.J η, ξ⟫_ℂ := by
  obtain ⟨_, y, hy, hy₀, hyJ, _⟩ := hη
  obtain ⟨_, x, hx, hx₀, hxJ, _⟩ := hξ
  exact tendsto_nhds_unique (hy₀.inner (𝕜 := ℂ) hxJ)
    ((hyJ.inner (𝕜 := ℂ) hx₀).neg.congr fun j => ((hy j).1.1.skew (hx j).1.1).symm)

/-- Left and right partial products at the n+1 cuts of a word. -/
structure Word (Ω : E) (A : Fin n → E → E) where
  left : Fin (n+1) → E
  right : Fin (n+1) → E
  first : left 0 = Ω
  last : right (Fin.last n) = Ω
  forward : ∀ i : Fin n, left i.succ = A i (left i.castSucc)
  backward : ∀ i : Fin n, right i.castSucc = A i (right i.succ)

variable {A B : Fin n → E → E}

/-- The vacuum matrix element with a single varied insertion. -/
def Word.insertion {Ω : E} (w : Word Ω A) (B : Fin n → E → E) (i : Fin n) : ℂ :=
  ⟪w.left i.castSucc, B i (w.right i.succ)⟫_ℂ

/-- Telescope at the level of matrix elements. There is no step where
the modular generator is pushed through an unbounded product. -/
theorem Word.sum_zero (w : Word M.Ω A)
    (hl : ∀ i, M.GraphApprox H D (w.left i)) (hr : ∀ i, M.GraphApprox H D (w.right i))
    (hb : ∀ i, WeakBracket M.J (A i) (B i) (w.left i.castSucc) (w.right i.succ)) :
    ∑ i, w.insertion B i = 0 := by
  let S := fun i => ⟪M.J (w.left i), w.right i⟫_ℂ
  have h₀ : S 0 = 0 := by
    have hs := (hl 0).skew (hr 0)
    rw [w.first, ← inner_conj_symm (M.Ω), (hr 0).vacuum, map_zero] at hs
    unfold S
    rw [w.first, ← neg_eq_zero, ← hs]
  have hn : S (Fin.last n) = 0 := by
    unfold S
    rw [w.last, (hl _).vacuum]
  have hd (i : Fin n) : w.insertion B i = S i.succ - S i.castSucc := by
    have hv := hb i
    unfold WeakBracket at hv
    rw [← w.forward, ← w.backward, (hl i.succ).skew (hr i.succ)] at hv
    exact hv.trans (by unfold S; abel)
  simp_rw [hd]
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  simpa only [h₀, hn, zero_add, add_zero] using
    (Fin.sum_univ_succ S).symm.trans (Fin.sum_univ_castSucc S)

end UniqueCFT.Diamond
end
