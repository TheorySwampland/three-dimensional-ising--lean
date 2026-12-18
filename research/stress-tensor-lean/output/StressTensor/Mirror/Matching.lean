module

public import StressTensor.Mirror.Scalar
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Abel

/-! The coefficient is determined by an asymptotic relation. Its graph
is linear even when the input supports and initial radii differ. Extend
it algebraically outside its natural domain only to simplify evaluation
on sums and differences. -/

@[expose] public section
noncomputable section
namespace StressTensor.Mirror

open Filter MeasureTheory QFTModel.Ising3D
open UniqueCFT.Mixing
open scoped Topology

variable {ν : CriticalState} {j : Unit.Channel} {F G : SpinConfiguration → ℝ}
    {c e d : ℝ}

def Matching (ν : CriticalState) (j : Unit.Channel) (F : SpinConfiguration → ℝ) (c : ℝ) : Prop :=
  ∃ u : Ambient ν, u =ᵐ[ν.val.toMeasure] F ∧
    Tendsto (fun t : ℝ => t^3 • (Q ν t u - c • forecast ν j.support t)) atTop (𝓝 0)

namespace Matching

theorem zero : Matching ν j 0 0 := by
  refine ⟨0, Lp.coeFn_zero ℝ 2 _, ?_⟩
  simp

theorem add (h : Matching ν j F c) (g : Matching ν j G e) :
    Matching ν j (F+G) (c+e) := by
  obtain ⟨u, hu, ht⟩ := h
  obtain ⟨v, hv, hs⟩ := g
  refine ⟨u+v, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_add u v, hu, hv] with ω he hf hg
    rw [he, Pi.add_apply, Pi.add_apply, hf, hg]
  have he := ht.add hs
  rw [zero_add] at he
  refine he.congr fun t => ?_
  rw [map_add, add_smul, ← smul_add]
  congr 1
  abel

theorem smul (h : Matching ν j F c) (e : ℝ) : Matching ν j (e • F) (e • c) := by
  obtain ⟨u, hu, ht⟩ := h
  refine ⟨e • u, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_smul e u, hu] with ω he hf
    rw [he, Pi.smul_apply, Pi.smul_apply, hf]
  have he := ht.const_smul e
  rw [smul_zero] at he
  refine he.congr fun t => ?_
  rw [smul_comm e, smul_sub, smul_smul, map_smul, smul_eq_mul]

theorem unique (hd : 0 < d)
    (hl : ∀ᶠ t : ℝ in atTop, d ≤ t^3 * ‖forecast ν j.support t‖)
    (h : Matching ν j F c) (g : Matching ν j F e) : c = e := by
  obtain ⟨u, hu, ht⟩ := h
  obtain ⟨v, hv, hs⟩ := g
  have he : u = v := Lp.ext (hu.trans hv.symm)
  subst v
  have hm := (ht.sub hs).norm
  rw [sub_zero, norm_zero] at hm
  by_contra hc
  have hp := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hc))
  obtain ⟨t, h₁, h₂, h₃⟩ := ((hm.eventually_lt_const (mul_pos hp hd)).and
    (hl.and (eventually_gt_atTop (0:ℝ)))).exists
  rw [← smul_sub, sub_sub_sub_cancel_left, ← sub_smul, norm_smul,
    Real.norm_eq_abs, abs_of_pos (pow_pos h₃ 3), norm_smul, Real.norm_eq_abs,
    mul_left_comm] at h₁
  exact h₁.not_ge (mul_le_mul_of_nonneg_left h₂ hp.le)

def domain (ν : CriticalState) (j : Unit.Channel) : Submodule ℝ (SpinConfiguration → ℝ) where
  carrier := {F | ∃ c, Matching ν j F c}
  zero_mem' := ⟨0, zero⟩
  add_mem' := by
    rintro F G ⟨c, hc⟩ ⟨e, he⟩
    exact ⟨_, hc.add he⟩
  smul_mem' := by
    rintro x F ⟨c, hc⟩
    exact ⟨_, hc.smul x⟩

theorem extension (hd : 0 < d)
    (hl : ∀ᶠ t : ℝ in atTop, d ≤ t^3 * ‖forecast ν j.support t‖) :
    ∃ L : (SpinConfiguration → ℝ) →ₗ[ℝ] ℝ,
      ∀ (F : SpinConfiguration → ℝ) (c : ℝ), Matching ν j F c → L F = c := by
  have hex (x : domain ν j) : ∃ c, Matching ν j x.val c := x.property
  choose f hf using hex
  let l : domain ν j →ₗ[ℝ] ℝ := {
    toFun := f
    map_add' := fun x y => unique hd hl (hf (x + y)) ((hf x).add (hf y))
    map_smul' := fun a x => unique hd hl (hf (a • x)) ((hf x).smul a) }
  obtain ⟨L, he⟩ := l.exists_extend
  refine ⟨L, fun F c h => ?_⟩
  let x : domain ν j := ⟨F, c, h⟩
  exact (DFunLike.congr_fun he x).trans (unique hd hl (hf x) h)

end Matching
end StressTensor.Mirror
end
