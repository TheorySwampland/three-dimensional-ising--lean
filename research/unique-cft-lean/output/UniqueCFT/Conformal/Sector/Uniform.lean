module

public import UniqueCFT.Conformal.Sector.Gap
import Mathlib.Tactic.Linarith

/-! Uniform continuity along a unitary orbit for varying intermediate
algebras. Domination by the two fixed endpoints is independent of
the moving cut. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sector

open UniqueCFT.Modular UniqueCFT.Modular.Inclusion UniqueCFT.Modular.Logarithm
open Geometry.Wedge Geometry.Sector Filter MeasureTheory Set
open scoped InnerProductSpace Topology Real

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω ξ : H} {M N P Q : VonNeumannAlgebra H} {G : Ground H} {F F' : Profile}

variable {U : ℕ → Motion H} {A B : ℕ → VonNeumannAlgebra H}

theorem Regular.orbit_limit (h : Regular Ω ξ M) (k : Regular Ω ξ N)
    (ha : ∀ n, M ≤ A n) (hb : ∀ n, A n ≤ N) (hc : ∀ n, M ≤ B n) (hd : ∀ n, B n ≤ N)
    (hu : ∀ n, U n Ω = Ω) (he : ∀ n, conjugate (U n) (A n) = B n)
    (ht : Tendsto (fun n => U n ξ) atTop (𝓝 ξ)) :
    Tendsto (fun n => value Ω ξ (A n) - value Ω ξ (B n)) atTop (𝓝 0) := by
  let X (n : ℕ) := (h.between k (ha n) (hb n)).standardAt
  let Y (n : ℕ) := (h.between k (hc n) (hd n)).standardAt
  let S (n : ℕ) := standard (X n).1 (X n).2
  let T (n : ℕ) := standard (Y n).1 (Y n).2
  let P := standard h.standardAt.1 h.standardAt.2
  let Q := standard k.standardAt.1 k.standardAt.2
  have hi (n : ℕ) : IntegrableOn (gap (S n) ξ) (Ioi 0) := (h.between k (ha n) (hb n)).finite
  have hj (n : ℕ) : IntegrableOn (gap (T n) ξ) (Ioi 0) := (h.between k (hc n) (hd n)).finite
  have hm : Tendsto (fun n => ∫ t in Ioi (0:ℝ), gap (S n) ξ t - gap (T n) ξ t)
      atTop (𝓝 (∫ _t in Ioi (0:ℝ), (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun t => gap Q ξ t - gap P ξ t)
      (fun n => (hi n).aestronglyMeasurable.sub (hj n).aestronglyMeasurable)
      (k.finite.sub h.finite) ?_ ?_
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs]
      have h₁ : gap P ξ t ≤ gap (S n) ξ t :=
        gap_mono (S₀ := P) (S₁ := S n) (localSpace_mono (ha n) _) ξ ht
      have h₂ : gap (S n) ξ t ≤ gap Q ξ t :=
        gap_mono (S₀ := S n) (S₁ := Q) (localSpace_mono (hb n) _) ξ ht
      have h₃ : gap P ξ t ≤ gap (T n) ξ t :=
        gap_mono (S₀ := P) (S₁ := T n) (localSpace_mono (hc n) _) ξ ht
      have h₄ : gap (T n) ξ t ≤ gap Q ξ t :=
        gap_mono (S₀ := T n) (S₁ := Q) (localSpace_mono (hd n) _) ξ ht
      exact abs_le.mpr ⟨by linarith only [h₁,h₄],by linarith only [h₂,h₃]⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
      have hp := ((ht.sub_const ξ).norm.const_mul 2).mul_const (2*‖ξ‖/t)
      rw [sub_self,norm_zero,mul_zero,zero_mul] at hp
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simp only [Real.norm_eq_abs]
      exact squeeze_zero (fun _ => abs_nonneg _)
        (fun n => abs_gap_shift (X n) (Y n) (hu n) (he n) ξ ht') hp
  rw [integral_zero] at hm
  have hp := hm.div_const (2*π)
  rw [zero_div] at hp
  apply hp.congr
  intro n
  rw [integral_sub (hi n) (hj n),sub_div,value_eq (X n),value_eq (Y n)]
  rfl

end UniqueCFT.Entropy.Sector
end
