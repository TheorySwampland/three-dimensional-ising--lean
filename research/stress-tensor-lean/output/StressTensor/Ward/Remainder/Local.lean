module

public import StressTensor.Ward.Remainder.Moment
public import StressTensor.Ward.Quadratic.Remainder
import StressTensor.Affine.Norm.Main
import StressTensor.Affine.Norm.Scalar.Global
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The order-n Taylor estimate and its velocity slope give a uniform
root mean square bound on every mask, including the inhomogeneous gain.
No boundary extension of the observation domain is required. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward.Remainder

open Filter QFTModel.Ising3D
open UniqueCFT.Overlap (varianceScale)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (mem_translate)
open StressTensor.Affine (strength)
open Quadratic (SlopeBound offset_norm)

variable {ν : CriticalState} {D : Finset Site} {s n : ℕ} {a M C : ℝ}
    {o : Site} {U : Variation}

theorem window_radius (hs : 0 < s) (hM : 1 ≤ M) (D : Finset Site) (o : Site)
    (i : Site) (hi : i ∈ window D s M o) : (latticeRadius (i-o):ℝ) ≤ M*s := by
  have hp : 0 < M := zero_lt_one.trans_le hM
  have h := mem_box_iff_latticeRadius_le.mp (mem_translate.mp (Finset.mem_inter.mp hi).2)
  rw [mul_comm]
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))

/-- Conditions in both score estimates, at the common amplitude L. -/
structure Controls (s : ℕ) (o : Site) (M L : ℝ) (U : Variation) : Prop where
  nonneg : 0 ≤ L
  velocity : ∀ i, (latticeRadius (i-o):ℝ) ≤ (M+1)*s → ∀ j, |U.1 i j| ≤ L*s
  lip : ∀ i k, (latticeRadius (i-o):ℝ) ≤ (M+1)*s → (latticeRadius (k-o):ℝ) ≤ (M+1)*s →
    ∀ j, |U.1 i j - U.1 k j| ≤ L * latticeRadius (i-k)
  gain : ∀ i, (latticeRadius (i-o):ℝ) ≤ M*s → |U.2 i| ≤ L

theorem controls (ha : 0 < a) (hM : 1 ≤ M) (hC : 0 ≤ C) (s : ℕ)
    (hu : OrderBound n C a o U) (hd : SlopeBound n C a o U) :
    Controls s o M ((C+1)*(2*M*(a*s))^n*(2*M)) U := by
  have hp : 0 < M := zero_lt_one.trans_le hM
  have hoff (i : Site) (hi : (latticeRadius (i-o):ℝ) ≤ (M+1)*s) :
      ‖offset a o i‖ ≤ 2*M*(a*s) := by
    rw [offset_norm ha]
    refine (mul_le_mul_of_nonneg_left hi ha.le).trans ?_
    rw [show 2*M*(a*s) = a*(2*M*s) by ring]
    gcongr
    linarith
  have hlo : C*(2*M*(a*s))^n ≤ (C+1)*(2*M*(a*s))^n*(2*M) :=
    (mul_le_mul_of_nonneg_right (by linarith : C ≤ C+1) (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) (by linarith))
  refine ⟨by positivity,?_,?_,?_⟩
  · intro i hi j
    refine (hu.1 i j).trans ?_
    calc
      _ ≤ (C+1)*(2*M*(a*s))^(n+1)/a := by
        gcongr
        · linarith
        · exact hoff i hi
      _ = _ := by rw [pow_succ]; field_simp
  · intro i k hi hk j
    exact (hd i k j).trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (max_le (hoff i hi) (hoff k hk)) n) hC).trans hlo) (by positivity))
  intro i hi
  have hf := hoff i (hi.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
  exact (hu.2 i).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hf n) hC).trans hlo)

theorem masks_all (ν : CriticalState) (n : ℕ) (hC : 0 ≤ C) :
    ∃ B > 0, ∀ᶠ s : ℕ in atTop, ∀ M : ℝ, 1 ≤ M → ∀ a : ℝ, 0 < a →
      ∀ (D : Finset Site) (o : Site) (U : Variation), OrderBound n C a o U →
      SlopeBound n C a o U →
      Masks ν (window D s M o) s U (B*M^(n+4)*(a*s)^n) := by
  obtain ⟨A,hA,hv⟩ := Affine.Norm.global_bound ν one_pos
  obtain ⟨J,hJ,hg⟩ := Affine.Norm.Scalar.global_bound ν one_pos
  refine ⟨(A+J)*(C+1)*2^(n+1), by positivity, ?_⟩
  filter_upwards [hv,hg,eventually_gt_atTop 0] with s h₁ h₂ hs
  intro M hM a ha D o U hu hd T
  have ht := controls ha hM hC s hu hd
  have hb (j : Site) : strength ν s j ^ 2 ≤ 1 / varianceScale ν s :=
    (UniqueCFT.Sharp.amplitude_sq ν (Nat.cast_pos.mpr hs)).le
  have hw := window_radius hs hM D o
  have hv' := h₁ M hM o _ hw _ hb T _ ht.nonneg _ ht.velocity ht.lip
  have hg' := h₂ M hM o _ hw _ hb T _ ht.nonneg U.2 (fun i hi => ht.gain i (hw i hi))
  refine ((hv'.add hg').mono ?_).congr (.of_forall fun y => ?_)
  · apply le_of_eq
    rw [mul_pow (2*M),mul_pow (2:ℝ) M,pow_succ,pow_add M]
    ring
  · simpa only [zero_add,add_zero] using
      (Affine.score_add ν (window D s M o) (strength ν s) U.1 0 0 U.2 y).symm

end StressTensor.Ward.Remainder
end
