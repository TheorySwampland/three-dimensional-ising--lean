module

public import UniqueCFT.Analysis.Rigidity.Velocity.Normal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two complementary controls on the normal constraints. A common
transverse direction absorbs the whole error by one translation.
A family of balanced constraints instead bounds the normal projection
of every supporting velocity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Slope

open Set Metric
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {S : Set E} {a d δ r C k : ℝ} {u x v : E} {V : E → E}

def Supports (F : E → ℝ) (S : Set E) (a : ℝ) (V : E → E) :=
  ∀ y ∈ S, F y ≤ fderiv ℝ F y (V y) + ‖fderiv ℝ F y‖ * a

def Inward (F : E → ℝ) (S : Set E) (δ : ℝ) (v : E) :=
  ‖v‖ ≤ 1 ∧ ∀ y ∈ S, δ * ‖fderiv ℝ F y‖ ≤ fderiv ℝ F y v

theorem Supports.shift (h : Supports F S a V) (ha : 0 ≤ a) (hd : 0 < δ)
    (hi : Inward F S δ v) :
    ‖(a/δ) • v‖ ≤ a/δ ∧ ∀ y ∈ S, F y ≤ fderiv ℝ F y (V y + (a/δ) • v) := by
  have hp := div_nonneg ha hd.le
  refine ⟨by rw [norm_smul_of_nonneg hp]; exact mul_le_of_le_one_right hp hi.1,?_⟩
  intro y hy
  rw [map_add,map_smul,smul_eq_mul]
  refine (h y hy).trans (add_le_add le_rfl ?_)
  have hs := mul_le_mul_of_nonneg_left (hi.2 y hy) hp
  rwa [← mul_assoc,div_mul_cancel₀ _ hd.ne',mul_comm a] at hs

variable [FiniteDimensional ℝ E] {N M : Submodule ℝ E} {A : E →L[ℝ] E}

def Balanced (F : E → ℝ) (S : Set E) (δ : ℝ) (N : Submodule ℝ E) :=
  ∀ u : E, ∃ y ∈ S, 0 < ‖fderiv ℝ F y‖ ∧
    fderiv ℝ F y u ≤ -(δ * ‖N.starProjection u‖) * ‖fderiv ℝ F y‖

theorem Balanced.control (hb : Balanced F S δ N) (hn : ∀ y ∈ S, 0 ≤ F y)
    (h : Supports F S a V) (hu : ∀ y ∈ S, ‖V y-u‖ ≤ d) :
    δ * ‖N.starProjection u‖ ≤ a + d := by
  obtain ⟨y,hy,hp,hf⟩ := hb u
  let L := fderiv ℝ F y
  have hm := (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hu y hy) hp.le)
  rw [map_sub,Real.norm_eq_abs] at hm
  have ht : 0 ≤ L (V y) + ‖L‖ * a := (hn y hy).trans (h y hy)
  change L u ≤ -(δ * ‖N.starProjection u‖) * ‖L‖ at hf
  apply (mul_le_mul_iff_left₀ (show 0 < ‖L‖ from hp)).mp
  linarith only [ht,hf,(abs_le.mp hm).2]

theorem Balanced.affine (hb : Balanced F S δ N) (hn : ∀ y ∈ S, 0 ≤ F y)
    (h : Supports F S a (fun y => u + A (y-x))) (hA : Slope C k M A)
    (hs : S ⊆ closedBall x r) :
    δ * ‖N.starProjection u‖ ≤ a + C*r := by
  refine hb.control hn h ?_
  intro y hy
  rw [add_sub_cancel_left]
  have hc := zero_le_one.trans (hA.rate.1.trans hA.rate.2)
  exact (hA.upper _).trans (mul_le_mul_of_nonneg_left
    (by rw [← dist_eq_norm]; exact mem_closedBall.mp (hs hy)) hc)

end UniqueCFT.Rigidity.Velocity.Slope
end
