module

public import UniqueCFT.Entropy.Loop.Fillet.Regular
public import UniqueCFT.Entropy.Loop.Fillet.Sandwich
public import UniqueCFT.Entropy.Loop.Fillet.Tie
import Mathlib.Tactic.Linarith

/-! Both physical parameter sweeps give a monotone plateau, with
its two endpoint heights expressed in the original lattice units. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Fillet

open Set Real

variable {s u v β x R : ℝ}

theorem height_zero_right (hs : 0 < s) (hu : 0 < u) (hb : β ∈ Icc 0 (1/2))
    (hx : 0 ≤ x) : height s u β x = 0 := by
  rw [height_right hs hu ⟨hb.1,angle_small hb⟩
    ((neg_nonpos.mpr (mul_nonneg hu.le (angle_sin hb))).trans hx),fixedHeight]
  split
  · rename_i hu'
    rw [le_antisymm hu' hx,drop,neg_zero,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero,
      sqrt_sq hu.le,sub_self]
  rfl

theorem height_far_left (hs : 0 < s) (hu : 0 < u) (hR : s+u ≤ R)
    (hx : x ≤ -R) (β : ℝ) : height s u β x = depth s u β :=
  height_left (hx.trans (neg_le_neg
    ((mul_le_of_le_one_right (add_pos hs hu).le (sin_le_one _)).trans hR)))

theorem plateau_b (hs : 0 < s) (hu : 0 < u) (hb : β ∈ Ioc 0 (1/2)) (hR : s+u ≤ R) :
    Plateau (fun t => height s u t) 0 β R 0 (depth s u β) := by
  have ht : Icc 0 β ⊆ Icc (0:ℝ) (1/2) := Icc_subset_Icc_right hb.2
  have h := height_far_left hs hu hR (show -R ≤ -R from le_rfl)
  refine ⟨⟨hb.1.le,measurable_height measurable_const measurable_const measurable_fst measurable_snd,
    fun x => (height_regular_b hs hu x).1.continuousOn.mono ht,
    fun x => (height_monotone_b hs hu x).mono ht,
    fun _ hi => height_untied hs hu (ht hi),?_⟩,
    fun _ _ _ => (height_range hs hu _ _).1,
    fun _ hi _ hx => height_zero_right hs hu (ht hi) hx,
    fun t _ _ hx => (height_far_left hs hu hR hx t).trans (h t).symm,
    fun t _ _ => (height_range hs hu t _).2.trans_eq (h t).symm,
    height_zero _ _ _,h _⟩
  exact fun _ hx => (height_zero_right hs hu (Ioc_subset_Icc_self hb) hx).trans
    (height_zero _ _ _).symm

theorem plateau_s (hs : 0 < s) (hu : 0 < u) (hb : β ∈ Ioc 0 (1/2))
    (hv : s ≤ v) (hR : v+u ≤ R) :
    Plateau (fun t => height t u β) s v R (depth s u β) (depth v u β) := by
  have ht : Icc s v ⊆ Ioi 0 := fun _ hx => hs.trans_le hx.1
  have ha := Ioc_subset_Icc_self hb
  have he {t : ℝ} (hi : t ∈ Icc s v) {y : ℝ} (hy : y ≤ -R) :=
    height_far_left (ht hi) hu ((add_le_add_left hi.2 u).trans hR) hy β
  refine ⟨⟨hv,measurable_height measurable_fst measurable_const measurable_const measurable_snd,
    fun x => (height_regular_s hu ha x).1.continuousOn.mono ht,
    fun x => (height_monotone_s hu ha x).mono ht,
    fun _ hi => height_untied (ht hi) hu ha,?_⟩,
    fun _ hi _ => (height_range (ht hi) hu _ _).1,
    fun _ hi _ hx => height_zero_right (ht hi) hu ha hx,
    fun _ hi _ hx => (he hi hx).trans (he hi le_rfl).symm,
    fun _ hi _ => (height_range (ht hi) hu β _).2.trans_eq (he hi le_rfl).symm,
    he ⟨le_rfl,hv⟩ le_rfl,he ⟨hv,le_rfl⟩ le_rfl⟩
  exact fun _ hx => (height_zero_right (hs.trans_le hv) hu ha hx).trans
    (height_zero_right hs hu ha hx).symm

end UniqueCFT.Entropy.Sweep.Shoulder.Fillet
end
