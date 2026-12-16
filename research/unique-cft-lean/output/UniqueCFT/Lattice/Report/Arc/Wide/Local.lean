module

public import UniqueCFT.Lattice.Report.Arc.Wide.Mean
public import UniqueCFT.Lattice.Report.Arc.ShiftRule
public import UniqueCFT.Lattice.Report.Arc.SingleChange
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A fixed cylinder test is insensitive to the exterior of the
aligned inner box at all polynomial orders. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Wide

open QFTModel.Ising3D Null Radial Instrument
open scoped Classical TensorProduct

variable {Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A]
    [FiniteDimensional ℝ A] {B : Null.Base A} {n : ℕ}
    {w : Weight} {a : Y} {q : A ⊗[ℝ] Space Y} {T : Reading B n Y}

private theorem real_gap (h : Posterior.Solved w a q T) (x : Site → Y)
    {r : ℕ} {f : (Site → Y) → ℝ} (hf : Reads (box r) f) (lb : ∀ y, |f y| ≤ 1)
    (l : A →ₗ[ℝ] ℝ) (p : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, ∀ y z,
      (1+(m:ℝ))^p * |Posterior.row w a q T l m x y f - Posterior.row w a q T l m x z f| ≤ C := by
  obtain ⟨M,_,hh⟩ := h.rapid
  obtain ⟨D,hD,hd⟩ := hh l p
  obtain ⟨d,C,hC,hc⟩ := Posterior.massGrowth w a q T l
  let t := M*(r+1)
  refine ⟨2*D + (1+(t:ℝ))^p * (2*(C*(1+(t:ℝ))^d)),by positivity,fun m y z => ?_⟩
  rcases le_total t m with hm|hm
  · let u : ↥(localized Y) := ⟨f,real_cylinder hf⟩
    let b := l (eval x (Posterior.reverse w a q T (1 ⊗ₜ[ℝ] u)))
    have hb (v) : (1+(m:ℝ))^p * |Posterior.row w a q T l m x v f - b| ≤ D := by
      have hh := hd m r hm x v u hf lb
      rw [map_sub] at hh
      rw [Posterior.row_expect]
      exact hh
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    refine (mul_le_mul_of_nonneg_left (abs_sub_le _ b _) (by positivity)).trans ?_
    rw [mul_add,abs_sub_comm b,two_mul]
    exact add_le_add (hb y) (hb z)
  have hb (v) : |Posterior.row w a q T l m x v f| ≤ C*(1+(t:ℝ))^d := by
    rw [Posterior.row_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ ((hc m x v).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (add_le_add_right (Nat.cast_le.mpr hm) _) d) hC))
    exact Finset.sum_le_sum fun i _ => (abs_mul _ _).trans_le
      (mul_le_of_le_one_right (abs_nonneg _) (lb _))
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  rw [two_mul]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add_right (Nat.cast_le.mpr hm) _) p)
    ((abs_sub _ _).trans (add_le_add (hb y) (hb z))) (abs_nonneg _) (by positivity)

theorem local_gap (h : Posterior.Solved w a q T) (x : Site → Y)
    {r : ℕ} {f : (Site → Y) → ℝ} (hf : Reads (box r) f)
    (l : A →ₗ[ℝ] ℝ) (p : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, ∀ y z,
      (1+(m:ℝ))^p * |Posterior.row w a q T l m x y f - Posterior.row w a q T l m x z f| ≤ C := by
  have : Nonempty Y := ⟨a⟩
  obtain ⟨D,hD⟩ := hf.boxBound Radial.standard
  let g := fun x => f x / D
  have hg : Reads (box r) g := fun y z hh => congrArg (· / D) (hf y z hh)
  obtain ⟨C,hC,hc⟩ := real_gap h x hg hD.normalize.size l p
  have he : f = D • g := funext fun y => (hD.scale y).symm
  refine ⟨|D| * C,mul_nonneg (abs_nonneg _) hC,fun m y z => ?_⟩
  rw [he,map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_sub,abs_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hc m y z) (abs_nonneg _)

end UniqueCFT.Report.Arc.Wide
end
