module

public import UniqueCFT.Lattice.Planar.Mixed.Smooth
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Smooth cumulative cutoffs for moving a free interface. Each move
keeps the existing plateaus and sets one smaller ball to height one,
while changing nothing outside its larger ball. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.PlanePartition

open Set Metric Filter
open scoped Topology

/-- A smooth, normalized displacement before multiplication by the layer width. -/
structure Cutoff where
  val : ℂ → ℝ
  smooth : ContDiff ℝ 2 val
  range : ∀ z, val z ∈ Icc 0 1

namespace Cutoff

variable {r : ℝ} {q z : ℂ}

instance : Zero Cutoff := ⟨⟨0,contDiff_const,fun _ => ⟨le_rfl,zero_le_one⟩⟩⟩

def bump (q : ℂ) (hr : 0 < r) : ContDiffBump q :=
  ⟨r/2,r,half_pos hr,half_lt_self hr⟩

def add (c : Cutoff) (q : ℂ) (hr : 0 < r) : Cutoff where
  val z := c.val z + bump q hr z * (1-c.val z)
  smooth := c.smooth.add ((bump q hr).contDiff.mul (contDiff_const.sub c.smooth))
  range z := by
    have hp := sub_nonneg.mpr (c.range z).2
    refine ⟨add_nonneg (c.range z).1 (mul_nonneg (bump q hr).nonneg hp),?_⟩
    linarith only [mul_le_of_le_one_left hp ((bump q hr).le_one (x := z))]

theorem le_add (c : Cutoff) (q : ℂ) (hr : 0 < r) : c.val ≤ (c.add q hr).val :=
  fun z => le_add_of_nonneg_right (mul_nonneg (bump q hr).nonneg
    (sub_nonneg.mpr (c.range z).2))

theorem add_inner (c : Cutoff) (hr : 0 < r) (hz : z ∈ ball q (r/2)) :
    (c.add q hr).val z = 1 := by
  have he : bump q hr z = 1 := (bump q hr).one_of_mem_closedBall (ball_subset_closedBall hz)
  simp only [add,he,one_mul]
  ring

theorem add_outside (c : Cutoff) (hr : 0 < r) (hz : r ≤ dist z q) :
    (c.add q hr).val z = c.val z := by
  simp only [add,(bump q hr).zero_of_le_dist hz,zero_mul,add_zero]

def plateau (c : Cutoff) := interior {z | c.val z = 1}

theorem plateau_mono {c d : Cutoff} (h : c.val ≤ d.val) : c.plateau ⊆ d.plateau :=
  interior_mono (fun z hz => le_antisymm (d.range z).2 (le_trans (le_of_eq (Eq.symm hz)) (h z)))

theorem ball_plateau (c : Cutoff) (q : ℂ) (hr : 0 < r) :
    ball q (r/2) ⊆ (c.add q hr).plateau :=
  interior_maximal (fun _ hz => c.add_inner hr hz) isOpen_ball

def width (c : Cutoff) (t : ℝ) := fun z => t*c.val z

theorem partition (c : Cutoff) {U W V : Set ℂ} (h : PlanePartition U W V)
    (hn : U.Nonempty) (hb : Bornology.IsBounded U ∨ Bornology.IsBounded V)
    (hi : Conical U V) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, PlanePartition (grow U V (c.width t)) W (rest U V (c.width t)) :=
  smooth_partition h hn hb hi (c.smooth.of_le (by norm_num)) (fun z => (c.range z).2)

theorem width_mono {c d : Cutoff} (h : c.val ≤ d.val) {t : ℝ} (ht : 0 ≤ t) :
    c.width t ≤ d.width t := fun z => mul_le_mul_of_nonneg_left (h z) ht

theorem width_zero (t : ℝ) : (0 : Cutoff).width t = 0 := by
  funext z
  exact mul_zero _

end Cutoff
end UniqueCFT.Entropy.Planar.PlanePartition
end
