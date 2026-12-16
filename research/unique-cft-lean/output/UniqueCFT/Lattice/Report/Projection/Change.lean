module

public import UniqueCFT.Lattice.Report.Radial.Read
import NonzeroQFT.AtlasUpperCubeGeometry
import IsingI.Harnack.Cut
import Mathlib.Tactic.Linarith

/-! A local reading is copied at all integer translates. A change of
the letter at the origin affects each copy by an exponentially small
amount. The same bound with a loss of two radii controls the weighted
radial increments of the resulting specification. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Projection

open QFTModel.Ising3D Radial
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticeRadius mem_box_iff_latticeRadius_le box_card_cast)
open IsingI.Harnack (radius_triangle radius_symm)
open scoped Classical

theorem summable_sites {t : ℝ} (ht : 0 ≤ t) (hl : t < 1) :
    Summable (fun i : Site => t ^ latticeRadius i) := by
  let X := Σ n : ℕ, ↥(box n)
  let g (u : X) := t ^ u.1
  have hs : Summable g := by
    apply (summable_sigma_of_nonneg (fun _ => pow_nonneg ht _)).mpr
    refine ⟨fun _ => (hasSum_fintype _).summable,?_⟩
    have hp (k : ℕ) := summable_pow_mul_geometric_of_norm_lt_one k
      (show ‖t‖ < 1 by rwa [Real.norm_eq_abs,abs_of_nonneg ht])
    refine ((((hp 3).mul_left 8).add ((hp 2).mul_left 12)).add
      (((hp 1).mul_left 6).add (hp 0))).congr fun n => ?_
    simp only [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_coe,
      nsmul_eq_mul]
    rw [show ((box n).card : ℝ) = (2*(n:ℝ)+1)^3 from box_card_cast n]
    ring
  let j : Site → X := fun i =>
    ⟨latticeRadius i,⟨i,mem_box_iff_latticeRadius_le.mpr le_rfl⟩⟩
  exact hs.comp_injective (show Function.Injective j from
    fun _ _ h => congrArg (fun u : X => u.2.val) h)

variable {A : Type} {r C : ℝ} {f : (Site → A) → ℝ} {w : Weight}

structure Decay (r C : ℝ) (f : (Site → A) → ℝ) : Prop where
  pos : 0 < r
  lt : r < 1
  nonneg : 0 ≤ C
  bound : ∀ x, |f x| ≤ C
  vary : ∀ (m : ℕ) (x y : Site → A), (∀ j ∈ box m, x j = y j) →
    |f x - f y| ≤ C * r^(m+1)

def shift (i : Site) (x : Site → A) : Site → A := fun j => x (i+j)

def change (a : A) (f : (Site → A) → ℝ) (i : Site) (x : Site → A) : ℝ :=
  f (shift i x) - f (shift i (Function.update x 0 a))

namespace Decay

variable (hf : Decay r C f)
include hf

theorem near (i : Site) (x y : Site → A) {m : ℕ}
    (he : ∀ j ∈ box m, x j = y j) (hl : latticeRadius i ≤ m) :
    |f (shift i x) - f (shift i y)| ≤ C * r^(m+1-latticeRadius i) := by
  rw [show m+1-latticeRadius i = m-latticeRadius i+1 by omega]
  refine hf.vary _ _ _ fun j hj => he (i+j) (mem_box_iff_latticeRadius_le.mpr ?_)
  have h := radius_triangle (i+j) i 0
  rw [add_sub_cancel_left,sub_zero,sub_zero] at h
  have := mem_box_iff_latticeRadius_le.mp hj
  omega

theorem change_le (a : A) (i : Site) (x : Site → A) :
    |change a f i x| ≤ 2*C * r^latticeRadius i := by
  unfold change
  cases h : latticeRadius i with
  | zero =>
    rw [pow_zero,mul_one]
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (hf.bound _) (hf.bound _))
  | succ n =>
    refine (hf.vary n _ _ ?_).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hf.nonneg]) (pow_nonneg hf.pos.le _))
    intro j hj
    refine (Function.update_of_ne (show i+j ≠ 0 from ?_) _ _).symm
    intro he
    have he' : j = 0 - i := by rw [← he, add_sub_cancel_left]
    have hh := mem_box_iff_latticeRadius_le.mp hj
    rw [he',radius_symm,sub_zero,h] at hh
    omega

theorem change_summable (a : A) (x : Site → A) :
    Summable (fun i => change a f i x) :=
  Summable.of_norm_bounded ((summable_sites hf.pos.le hf.lt).mul_left (2*C))
    (fun i => (Real.norm_eq_abs _).trans_le (hf.change_le a i x))

theorem weighted (hw : w.value^2*r < 1) (a : A) (i : Site) {m : ℕ}
    (x y : Site → A) (he : ∀ j ∈ box m, x j = y j) :
    w.value^(m+1) * |change a f i x - change a f i y| ≤
      (4*C) * (w.value^2*r)^latticeRadius i := by
  let d := latticeRadius i
  have hw₀ := w.pos
  have hr := hf.pos
  have hC := hf.nonneg
  rw [mul_pow,← pow_mul]
  rcases le_or_gt (m+1) (2*d) with h|h
  · have hu := (abs_sub _ _).trans (add_le_add (hf.change_le a i x) (hf.change_le a i y))
    refine (mul_le_mul (pow_le_pow_right₀ w.lo.le h) hu (abs_nonneg _) (by positivity)).trans_eq ?_
    unfold d
    ring
  have hl : latticeRadius i ≤ m := by unfold d at h; omega
  have he' : ∀ j ∈ box m, Function.update x 0 a j = Function.update y 0 a j := by
    intro j hj
    by_cases hj' : j = 0
    · simp [hj']
    rw [Function.update_of_ne hj',Function.update_of_ne hj',he j hj]
  have hsub : |change a f i x - change a f i y| ≤ 4*C * r^(m+1-d) := by
    rw [change,change,sub_sub_sub_comm]
    refine (abs_sub _ _).trans ((add_le_add (hf.near i x y he hl)
      (hf.near i _ _ he' hl)).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [hC]) (by positivity)
  refine (mul_le_mul_of_nonneg_left hsub (by positivity)).trans ?_
  let k := m+1-2*d
  have hp : (w.value*r)^k ≤ 1 := pow_le_one₀ (mul_nonneg hw₀.le hr.le) (show w.value*r ≤ 1 from
    (mul_le_mul_of_nonneg_right (by nlinarith only [w.lo] : w.value ≤ w.value^2) hr.le).trans
      hw.le)
  have he₁ : m+1 = 2*d+k := by unfold k; omega
  have he₂ : m+1-d = d+k := by omega
  rw [he₂,he₁,pow_add,pow_add]
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_right (by positivity) hp)
  rw [mul_pow]
  unfold d
  ring

end Decay
end UniqueCFT.Report.Projection
end
