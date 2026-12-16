module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-! Straighten finitely many transverse crossings independently.
Only signs on a prescribed closed part of the contour have to be
preserved. The resulting continuous function agrees with the
specified local linear coordinate in an entire neighborhood. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open Set Filter Metric
open scoped Topology

def SameSign (x y : ℝ) : Prop := (0 < x ↔ 0 < y) ∧ (x < 0 ↔ y < 0)

namespace SameSign

variable {x y z b : ℝ}

theorem refl (x : ℝ) : SameSign x x := ⟨Iff.rfl,Iff.rfl⟩

theorem trans (h : SameSign x y) (k : SameSign y z) : SameSign x z :=
  ⟨h.1.trans k.1,h.2.trans k.2⟩

theorem symm (h : SameSign x y) : SameSign y x := ⟨h.1.symm,h.2.symm⟩

theorem at_zero (h : SameSign x y) (hx : x = 0) : y = 0 := by
  rw [hx] at h
  exact le_antisymm (not_lt.mp (mt h.1.mpr (lt_irrefl _)))
    (not_lt.mp (mt h.2.mpr (lt_irrefl _)))

theorem blend (h : SameSign x y) (hb : b ∈ Icc (0:ℝ) 1) :
    SameSign x ((1-b)*x + b*y) := by
  have ha := sub_nonneg.mpr hb.2
  rcases lt_trichotomy x 0 with hx|hx|hx
  · have hy := h.2.mp hx
    have he : (1-b)*x+b*y < 0 := by
      rcases hb.1.eq_or_lt with hz|hz
      · simpa [← hz] using hx
      exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos ha hx.le)
        (mul_neg_of_pos_of_neg hz hy)
    exact ⟨iff_of_false (not_lt.mpr hx.le) (not_lt.mpr he.le),iff_of_true hx he⟩
  · rw [h.at_zero hx,hx,mul_zero,mul_zero,add_zero]
    exact refl _
  have hy := h.1.mp hx
  have he : 0 < (1-b)*x+b*y := by
    rcases hb.1.eq_or_lt with hz|hz
    · simpa [← hz] using hx
    exact add_pos_of_nonneg_of_pos (mul_nonneg ha hx.le) (mul_pos hz hy)
  exact ⟨iff_of_true hx he,iff_of_false (not_lt.mpr hx.le) (not_lt.mpr he.le)⟩

end SameSign

theorem straighten {ι : Type*} {f : ℂ → ℝ} {S : Set ℂ} {p : ι → ℂ} {g : ι → ℂ → ℝ}
    (hf : Continuous f) (hp : Function.Injective p) (hg : ∀ i, Continuous (g i))
    (hs : ∀ i, ∀ᶠ z in 𝓝 (p i), z ∈ S → SameSign (f z) (g i z)) (I : Finset ι) :
    ∃ F : ℂ → ℝ, Continuous F ∧ (∀ z ∈ S, SameSign (f z) (F z)) ∧
      ∀ i ∈ I, ∀ᶠ z in 𝓝 (p i), F z = g i z := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨f,hf,fun _ _ => SameSign.refl _,by simp⟩
  | @insert j I hj ih =>
    obtain ⟨F,hF,hsF,hgF⟩ := ih
    have hh : p j ∉ p '' (I : Set ι) := fun hz => hj (hp.mem_set_image.mp hz)
    have knear := (hs j).and ((I.finite_toSet.image p).isClosed.isOpen_compl.eventually_mem hh)
    obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp knear
    let b : ContDiffBump (p j) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
    refine ⟨fun z => (1-b z)*F z+b z*g j z,?_,?_,?_⟩
    · exact ((continuous_const.sub b.continuous).mul hF).add (b.continuous.mul (hg j))
    · intro z hz
      by_cases h : z ∈ closedBall (p j) r
      · exact (hsF z hz).trans (((hsF z hz).symm.trans ((hsub h).1 hz)).blend
          ⟨b.nonneg,b.le_one⟩)
      have he : b z = 0 := b.zero_of_le_dist (le_of_not_ge (mt mem_closedBall.mpr h))
      simpa only [he,sub_zero,one_mul,zero_mul,add_zero] using hsF z hz
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · filter_upwards [ball_mem_nhds (p i) (half_pos hr)] with z hz
        have he : b z = 1 := b.one_of_mem_closedBall (ball_subset_closedBall hz)
        simp [he]
      have hdist : r < dist (p i) (p j) :=
        lt_of_not_ge fun h => (hsub (mem_closedBall.mpr h)).2 (mem_image_of_mem p hi)
      filter_upwards [hgF i hi,(continuous_id.dist (continuous_const (y := p j))).continuousAt.eventually
        (lt_mem_nhds hdist)] with z he hz
      have hb : b z = 0 := b.zero_of_le_dist (le_of_lt hz)
      simp [hb,he]

end UniqueCFT.Entropy.Sweep.Curve
end
