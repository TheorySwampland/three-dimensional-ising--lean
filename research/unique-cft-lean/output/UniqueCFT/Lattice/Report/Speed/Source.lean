module

public import UniqueCFT.Lattice.Report.Speed.Weight
public import UniqueCFT.Lattice.Report.ReverseBuffer
public import UniqueCFT.Lattice.Report.Speed.Flip
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Ring

/-! A translated density for the microscopic variation of log weight.
The same lexicographic past is used at every site and at every radius.
Truncating the density at distance l leaves a geometric error. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial

open QFTModel.Ising3D
open Allowed (evaluation)
open Instrument (overwrite)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open scoped Classical

variable {A : Type} [Fintype A] (w : Weight) (a : A) (h : Space A)
    {S : Finset Site} (x y : Site → A) (i : Site)

def past (a : A) (x : Site → A) (j : Site) := if ordinal j < 0 then x j else a

def density (x : Site → A) : Space A →L[ℝ] ℝ :=
  read w (Function.update (past a x) 0 (x 0)) - read w (Function.update (past a x) 0 a)

def shift (i : Site) (x : Site → A) (j : Site) := x (j+i)

def source (i : Site) (x : Site → A) := density w a (shift i x) h

omit [Fintype A] in
theorem past_fill (z : ↥S → A) (k : ↥S) :
    (fun j => overwrite S (fun _ => a) (before z (fun _ => a) (rank S k.val)) (j+k.val)) =
      past a (shift k.val (Update.fill S a z)) := by
  funext j
  by_cases hj : j + k.val ∈ S
  · simp only [past,shift,Update.fill,overwrite,dite_eq_left hj,before,rank_iff hj k.property,
      ordinal_add]
  simp [past,shift,Update.fill,overwrite,hj]

theorem increment_source (z : ↥S → A) (k : ↥S) :
    increment w (fun _ => a) z (fun _ => a) k h = source w a h k.val (Update.fill S a z) := by
  have hz : shift k.val (Update.fill S a z) 0 = z k := by
    simp [shift,Update.fill,k.property]
  simp only [increment,source,density,evaluation,past_fill,hz]

theorem score_source (z : ↥S → A) :
    score w (fun _ => a) z (fun _ => a) h =
      ∑ i ∈ S, source w a h i (Update.fill S a z) := by
  rw [score,ordered,sum_apply]
  simp_rw [increment_source]
  exact Finset.sum_coe_sort S (fun i => source w a h i (Update.fill S a z))

theorem read_bound : |read w x h| ≤ w.cost * ‖h‖ :=
  read_le w x h

theorem source_bound : |source w a h i x| ≤ 2 * (w.cost * ‖h‖) := by
  rw [source,density,sub_apply,two_mul]
  exact (abs_sub _ _).trans (add_le_add (read_bound _ _ _) (read_bound _ _ _))

theorem read_truncation (l : ℕ) :
    |read w x h - ∑ k ∈ Finset.range l, term w x h k| ≤
      w.value⁻¹ ^ l * (w.cost * ‖h‖) := by
  change |(∑' k, term w x h k) - _| ≤ _
  rw [← (term_summable w x h).sum_add_tsum_nat_add l,add_sub_cancel_left]
  rw [← Real.norm_eq_abs,Weight.cost]
  apply tsum_of_norm_bounded (f := fun i => term w x h (i+l))
    (((hasSum_geometric_of_lt_one (inv_nonneg.mpr w.pos.le) w.decay).mul_right ‖h‖).mul_left
      (w.value⁻¹ ^ l))
  intro k
  exact (term_le w x h (k+l)).trans_eq (by rw [add_comm k l,pow_add,mul_assoc])

def localized (i : Site) (l : ℕ) (x : Site → A) : ℝ :=
  let y := past a (shift i x)
  (∑ k ∈ Finset.range l, term w (Function.update y 0 (x i)) h k) -
    ∑ k ∈ Finset.range l, term w (Function.update y 0 a) h k

theorem source_truncation (l : ℕ) :
    |source w a h i x - localized w a h i l x| ≤ 2 * (w.value⁻¹ ^ l * (w.cost * ‖h‖)) := by
  have he : shift i x 0 = x i := by simp [shift]
  simp only [source,density,sub_apply,he,localized]
  rw [← Real.dist_eq,two_mul]
  exact (dist_sub_sub_le _ _ _ _).trans (add_le_add
    ((Real.dist_eq _ _).trans_le (read_truncation _ _ _ _))
    ((Real.dist_eq _ _).trans_le (read_truncation _ _ _ _)))

theorem localized_bound (l : ℕ) :
    |localized w a h i l x| ≤ 4 * (w.cost * ‖h‖) := by
  have ht := source_truncation w a h x i l
  have hp := pow_le_one₀ (inv_nonneg.mpr w.pos.le) w.decay.le (n := l)
  have h₁ := mul_le_of_le_one_left (mul_nonneg w.cost_pos.le (norm_nonneg h)) hp
  rw [abs_sub_comm] at ht
  have hh := abs_sub_le (localized w a h i l x) (source w a h i x) 0
  rw [sub_zero,sub_zero] at hh
  linarith only [ht,h₁,hh,source_bound w a h x i]

theorem localized_reads (l : ℕ) : Reads (around i l) (localized w a h i l) := by
  intro x y hxy
  have hi : x i = y i :=
    hxy i (mem_around.mpr (by rw [sub_self]
                              exact (mem_box_iff_latticeRadius_le.mp (zero_box l))))
  have he (b : A) (k : ℕ) (hk : k ∈ Finset.range l) :
      term w (Function.update (past a (shift i x)) 0 b) h k =
        term w (Function.update (past a (shift i y)) 0 b) h k := by
    apply congrArg (fun z => w.value⁻¹ ^ k * h k z)
    funext t
    have hx := mem_around.mp t.property
    rw [sub_zero] at hx
    have hy : x (t.val+i) = y (t.val+i) :=
      hxy _ (mem_around.mpr (by rw [add_sub_cancel_right]
                                exact hx.trans (Finset.mem_range.mp hk).le))
    by_cases ht : t.val = 0
    · simp [Finset.restrict,ht]
    simp [Finset.restrict,Function.update_of_ne ht,past,shift,hy]
  simp only [localized,hi]
  exact congrArg₂ (· - ·) (Finset.sum_congr rfl (he _)) (Finset.sum_congr rfl (he _))

end UniqueCFT.Report.Radial
end
