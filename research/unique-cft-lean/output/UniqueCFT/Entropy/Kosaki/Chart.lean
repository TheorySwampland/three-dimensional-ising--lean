module

public import UniqueCFT.Entropy.Kosaki.Draw
public import UniqueCFT.Entropy.Kosaki.Coupling
import Mathlib.Tactic.Ring

/-! Canonical reindexing from a two-copy table to a draw of its two
full records. The two vectors used by the weak Gram argument are scalar
observables times the same change-of-measure factor. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Fiber Transfer MeasureTheory

variable {U V B C R : Type*} [Fintype B] [Fintype C] [Fintype R]
    {ρ : Matrix (U × V) (U × V) ℝ}

namespace TwoCopy

/-- Reassemble the two independent complete records. -/
def reindex (M : TwoCopy ρ B C R) :
    ((B × C) × U × V) ≃ ((B × R) × U × V) × ((B × R) × U × V) where
  toFun x :=
    (((M.copies x.1).1.2, x.2.1, (M.copies x.1).1.1),
      (M.copies x.1).2.2, (M.copies x.1).2.1, x.2.2)
  invFun y := (M.copies.symm ((y.1.2.2, y.1.1), y.2.2.1, y.2.1), y.1.2.1, y.2.2.2)
  left_inv x := by simp
  right_inv y := by simp

/-- The mass condition on the draw only specifies the two marginals.
The table itself need not be their product. -/
def chart [Fintype U] [Fintype V] (M : TwoCopy ρ B C R)
    (T : ((B × R) × U × V) → ((B × R) × U × V) → ℝ)
    (hn : ∀ w x, amplitude M.p M.g M.D w x ≠ 0)
    (hl : ∀ w x, row T (w, x) = amplitude M.p M.g M.D w x ^ 2)
    (hr : ∀ w x, col T (w, x) = amplitude M.p M.g M.D w x ^ 2) :
    VacuumChart T M.vacuum where
  e := M.reindex
  nonzero _ _ := mul_ne_zero (hn _ _) (hn _ _)
  mass w x := by
    simp only [reindex, Equiv.coe_fn_mk, hl, hr]
    exact (mul_pow _ _ 2).symm

variable {A D : Type*} [Fintype A] [Fintype D] {T : A → D → ℝ}

/-- Ratio of the conditional local reference amplitude and the
independent product vacuum, including the spectator amplitude. -/
def correction (M : TwoCopy ρ B C R) (w : B × C) (u : U × V) :=
  M.c w.1 w.2 * M.g w.1 u / M.vacuum w u

theorem read_embed (M : TwoCopy ρ B C R) (W : VacuumChart T M.vacuum)
    (f : B → U × V → ℝ) (a : A) (b : D) :
    W.read (embed M.g M.c f) a b =
      let wu := W.e.symm (a, b)
      M.correction wu.1 wu.2 * f wu.1.1 wu.2 := by
  simp only [VacuumChart.read, correction, embed, LinearMap.coe_mk, AddHom.coe_mk,
    PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem read_conditionalVector (M : TwoCopy ρ B C R) (W : VacuumChart T M.vacuum)
    {ι : Type*} (h : ι → R → ℝ) (i j : ι) (f : B → U × V → ℝ) (a : A) (b : D) :
    W.read (M.conditionalVector h i j (embed M.g M.c f)) a b =
      let wu := W.e.symm (a, b)
      (∑ r, M.p (wu.1.1, r) * h i r * h j r) * (M.correction wu.1 wu.2 * f wu.1.1 wu.2) := by
  simp only [VacuumChart.read, conditionalVector, correction, embed, LinearMap.coe_mk,
    AddHom.coe_mk, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul]
  ring

end TwoCopy
end UniqueCFT.Entropy.Kosaki
end
