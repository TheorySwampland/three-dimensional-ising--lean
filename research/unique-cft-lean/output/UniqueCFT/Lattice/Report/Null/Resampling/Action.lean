module

public import UniqueCFT.Lattice.Report.Null.Resampling.Variation
public import UniqueCFT.Lattice.Report.Null.Gauge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The scalar action of one resampling component. Far outside the
resampled box, weighted variations have arbitrary extra decay in the
box radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Resampling

open QFTModel.Ising3D Instrument
open scoped Classical

variable {Y : Type} [Fintype Y] {M : Row Y} {r C : ℝ} {d : ℕ}

def action (M : Row Y) (k : ℕ) (f : (Site → Y) → ℝ) (x : Site → Y) :=
  ∑ z : Word Y k, M k x z * f (overwrite (box k) x z)

theorem VariationBound.bound (h : VariationBound M r d C) (p k : ℕ)
    (f : ↥(localized Y)) (x : Site → Y) :
    |action M k f.val x| ≤ C*(1+(k:ℝ))^d * gauge p f := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun z => |M k x z| * gauge p f) fun z _ => ?_).trans ?_
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (gauge_point _ _ _) (abs_nonneg _)
  rw [←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (h.total k x) (apply_nonneg _ _)

theorem geometric_control (hr : 0 ≤ r) (hu : r < 1) (p : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ k n : ℕ, 2*k ≤ n → (1+(n:ℝ))^p * r^(n-k) ≤ D := by
  obtain ⟨D,hD⟩ := (tendsto_pow_const_mul_const_pow_of_lt_one p hr hu).bddAbove_range
  refine ⟨max 1 (3^p * D),zero_le_one.trans (le_max_left _ _),fun k n hn => ?_⟩
  by_cases he : n = 0
  · simp [he]
  have hb : 1+(n:ℝ) ≤ 3*((n-k:ℕ):ℝ) := by
    exact_mod_cast (show 1+n ≤ 3*(n-k) by omega)
  refine le_trans ?_ (le_max_right _ _)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb p)
    (pow_nonneg hr _)).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hD (Set.mem_range_self (n-k))) (by positivity)

theorem VariationBound.far (h : VariationBound M r d C) (p : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (k n : ℕ), 2*k ≤ n → ∀ (x y : Site → Y),
      (∀ i ∈ box n, x i = y i) → ∀ f : ↥(localized Y),
      (1+(n:ℝ))^p * |action M k f.val x - action M k f.val y| ≤
        D*(1+(k:ℝ))^d * gauge p f := by
  obtain ⟨G,hG,hg⟩ := geometric_control h.lower h.upper p
  refine ⟨C*G+C,add_nonneg (mul_nonneg h.pos hG) h.pos,fun k n hn x y hxy f => ?_⟩
  let N := (1+(n:ℝ))^p
  let D := C*(1+(k:ℝ))^d
  let g := gauge p f
  have hN : 0 ≤ N := by unfold N; positivity
  have hD : 0 ≤ D := mul_nonneg h.pos (by positivity)
  have hp : 0 ≤ g := apply_nonneg _ _
  have he (z : Word Y k) :
      N * |M k x z * f.val (overwrite (box k) x z) -
        M k y z * f.val (overwrite (box k) y z)| ≤
      N * |M k x z-M k y z| * g + |M k y z| * g := by
    let u := overwrite (box k) x z
    let v := overwrite (box k) y z
    have h₁ : N * |f.val u - f.val v| ≤ g := gauge_gap p f (m := n) fun i hi => by
      by_cases hi' : i ∈ box k <;> simp [u,v,overwrite,hi',hxy i hi]
    rw [show M k x z * f.val u - M k y z * f.val v =
      (M k x z - M k y z) * f.val u + M k y z * (f.val u - f.val v) by ring]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hN).trans ?_
    rw [abs_mul,abs_mul,mul_add,←mul_assoc,mul_left_comm N |M k y z|]
    exact add_le_add (mul_le_mul_of_nonneg_left (gauge_point p f u)
      (mul_nonneg hN (abs_nonneg _))) (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))
  rw [action,action,←Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hN).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun z _ => he z)).trans ?_
  rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.sum_mul,←Finset.mul_sum]
  have hv : N * (∑ z, |M k x z-M k y z|) ≤ D*G := by
    refine (mul_le_mul_of_nonneg_left (h.vary k n (by omega) x y hxy) hN).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hg k n hn) hD
  refine (add_le_add (mul_le_mul_of_nonneg_right hv hp)
    (mul_le_mul_of_nonneg_right (h.total k y) hp)).trans_eq ?_
  unfold D g
  ring

end UniqueCFT.Report.Null.Resampling
end
