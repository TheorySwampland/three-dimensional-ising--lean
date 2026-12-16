module

public import UniqueCFT.Conformal.Magnetic.Difference
public import UniqueCFT.Analysis.Stencil.Scale
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A pair of smooth diamond orbits produces bounded local
approximations to the difference of their skew generators.
The finite order is selected once for the entire small-width family. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Magnetic

open Geometry.Wedge Stencil Filter
open scoped Topology ContDiff InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

structure SmoothOrbit (U : ℝ → ℝ → Motion E) (v : ℝ → E) (g : ℝ → ℝ) : Prop where
  smooth : ∀ᶠ h : ℝ in 𝓝[>] 0, ContDiff ℝ ∞ (fun s => U h s (v h))
  bound : ∀ j : ℕ, ∃ C : ℝ, ∀ᶠ h : ℝ in 𝓝[>] 0,
    ∀ s : ℝ, ‖iteratedDeriv j (fun x => U h x (v h)) s‖ ≤ C * g h

/-- The image of the very same bounded observable is localized
for both signs. Its vacuum approximation is faster than any power. -/
structure Cutoff (Ω : E) (M : ℝ → VonNeumannAlgebra E) (g : ℝ → ℝ) (v : ℝ → E)
    (U V : ℝ → ℝ → Motion E) (A : ℝ → E →L[ℂ] E) : Prop where
  norm_bound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ‖A h‖ ≤ C * g h * (1 + |Real.log h|)
  rapid : Rapid (fun h => ‖A h Ω - v h‖)
  self : ∀ᶠ h : ℝ in 𝓝[>] 0, IsSelfAdjoint (A h)
  plus : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ s, (U h s).conjStarAlgEquiv (A h) ∈ M h
  minus : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ s, (V h s).conjStarAlgEquiv (A h) ∈ M h

variable {Ω : E} {M : ℝ → VonNeumannAlgebra E} {g : ℝ → ℝ} {v Y : ℝ → E}
    {U V : ℝ → ℝ → Motion E} {A : ℝ → E →L[ℂ] E} {ε : ℝ}

def tangent (U : ℝ → ℝ → Motion E) (v : ℝ → E) (h : ℝ) :=
  deriv (fun s => U h s (v h)) 0

theorem SmoothOrbit.limit (hu : SmoothOrbit U v g) (he : 0 < ε) {n : ℕ}
    (hn : Tendsto (fun h : ℝ => g h * (h^ε)^(n+1)) (𝓝[>] 0) (𝓝 0))
    (hΩ : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ s, U h s Ω = Ω)
    (ha : Rapid (fun h => ‖A h Ω - v h‖)) :
    Tendsto (fun h => difference n (h^ε) (U h) (A h) Ω - tangent U v h)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hc⟩ := hu.bound (n+2)
  have ht := ((ha ε he).const_mul (cost n)).add (hn.const_mul (errorCost n*C))
  rw [mul_zero, mul_zero, zero_add] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [hu.smooth, hc, hΩ, self_mem_nhdsWithin] with h hs hb hΩ' (hh : 0 < h)
  exact (difference_error n (Real.rpow_pos_of_pos hh ε) hΩ' (A h) hs hb).trans_eq (by ring)

theorem boundedDerivative_of_orbits (hg : PowerControl g) (he : 0 < ε)
    (hu : SmoothOrbit U v g) (hv : SmoothOrbit V v g)
    (hU : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ s, U h s Ω = Ω)
    (hV : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ s, V h s Ω = Ω)
    (ha : Cutoff Ω M g v U V A)
    (hy : ∀ᶠ h : ℝ in 𝓝[>] 0, Y h = tangent U v h - tangent V v h) :
    BoundedDerivative Ω M g Y ε := by
  obtain ⟨n, hn⟩ := hg.order he
  obtain ⟨C, hc, hnorm⟩ := ha.norm_bound
  let B h := difference n (h^ε) (U h) (A h) - difference n (h^ε) (V h) (A h)
  have hp := cost_nonneg n
  refine ⟨B, 2*cost n*C + 1, by positivity, ?_, ?_⟩
  · filter_upwards [ha.self, ha.plus, ha.minus, hnorm, hU, hV, hg.nonneg,
      self_mem_nhdsWithin] with h hs hl hr hb hf hf' hhg (hh : 0 < h)
    refine ⟨sub_mem (difference_mem n _ hl) (difference_mem n _ hr),
      (difference_self n _ _ hs).sub (difference_self n _ _ hs), ?_, ?_⟩
    · simp only [B, sub_apply, inner_sub_right, difference_centered n _ hf,
        difference_centered n _ hf', sub_self]
    have hco : ‖B h‖ ≤ 2*cost n*C * g h * h^(-ε) * (1 + |Real.log h|) := by
      have hw := Real.rpow_pos_of_pos hh ε
      have hi := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hp) (inv_pos.mpr hw).le
      refine (norm_sub_le _ _).trans ((add_le_add
        ((difference_norm n hw (U h) (A h)).trans hi)
        ((difference_norm n hw (V h) (A h)).trans hi)).trans_eq ?_)
      rw [Real.rpow_neg hh.le]
      ring
    exact hco.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hhg) (by positivity))
      (by positivity))
  · have ht := (hu.limit he hn hU ha.rapid).sub (hv.limit he hn hV ha.rapid)
    rw [sub_zero] at ht
    refine ht.congr' ?_
    filter_upwards [hy] with h hh
    rw [hh, show B h = _ from rfl, sub_apply]
    abel

end UniqueCFT.Magnetic
end
