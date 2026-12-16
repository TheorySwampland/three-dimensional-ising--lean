module

public import UniqueCFT.Entropy.Pulse.RampStack
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Lower every finite level by half a step and retain the common
base wherever it is higher. Every increment stays inside the original
flat piece of the stack, and no intermediate level exceeds the target. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Layer.Ramp

open Set MeasureTheory

variable {L u v c M β γ : ℝ} {f : ℝ → ℝ} {n : ℕ}

/-- The stack truncated from below at its common initial value. -/
def loweredLevel (u v c M β : ℝ) (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :=
  max (base u v c M β f x) (level u v c M β f n x - β/2)

theorem loweredLevel_zero (hβ : 0 < β) (u v c M : ℝ) (f : ℝ → ℝ) :
    loweredLevel u v c M β f 0 = base u v c M β f := by
  funext x
  rw [loweredLevel,level_zero,max_eq_left (sub_le_self _ (half_pos hβ).le)]

namespace Data

variable (d : Data L u v c M f)

include d

theorem lowered_lip (β : ℝ) (n : ℕ) : Lip (loweredLevel u v c M β f n) :=
  (base_lip d.lip _ _ _ _ _).max ((level_lip d.lip _ _ _ _ _ n).sub (Lip.const _))

theorem lowered_le (hβ : 0 < β) (n : ℕ) : loweredLevel u v c M β f n ≤ f :=
  fun x => max_le (min_le_left _ _) (sub_le_iff_le_add.mpr (d.below hβ _ x))

theorem lowered_band (hβ : 0 < β) (he : β ≤ γ) (n : ℕ) :
    Band u v c γ f (loweredLevel u v c M β f n) ∧ loweredLevel u v c M β f n ≤ f := by
  have h₁ := d.band hβ he 0
  rw [level_zero] at h₁
  have h₂ : Band u v c γ f f :=
    ⟨d.lip,d.lower,fun _ => le_add_of_nonneg_right (hβ.le.trans he),fun _ _ => rfl⟩
  exact ⟨h₁.between h₂ (d.lowered_lip _ _) (fun _ => le_max_left _ _) (d.lowered_le hβ n),
    d.lowered_le hβ n⟩

theorem lowered_raise (hβ : 0 < β) (n : ℕ) :
    Raise L β (loweredLevel u v c M β f n) (loweredLevel u v c M β f (n+1)) := by
  have hu := d.raise hβ n
  obtain ⟨b,hb⟩ := hu.flat
  refine ⟨fun x => max_le_max le_rfl (sub_le_sub_right (hu.mono x) _),fun x => ?_,
    max c (b-β/2),?_⟩
  · apply max_le
    · exact (le_max_left _ _).trans (le_add_of_nonneg_right hβ.le)
    exact le_trans (show level u v c M β f (n+1) x - β/2 ≤ level u v c M β f n x - β/2 + β by
        linarith only [hu.height x]) (add_le_add_left (le_max_right _ _) _)
  have ht : closure {x | level u v c M β f (n+1) x ≠ level u v c M β f n x} ⊆
      {x | M ≤ score u v M β x} := by
    apply closure_minimal _ (isClosed_le continuous_const (score_lip _ _ _ _).continuous)
    intro x hx
    apply le_of_not_gt
    intro h
    have hz : target u v c M β f x ≤ 0 := min_le_of_right_le (sub_nonpos.mpr h.le)
    exact hx (by rw [level,level,stack_zero hβ _ hz,stack_zero hβ _ hz])
  have hs : {x | loweredLevel u v c M β f (n+1) x ≠ loweredLevel u v c M β f n x} ⊆
      {x | level u v c M β f (n+1) x ≠ level u v c M β f n x} :=
    fun _ hx h => hx (by rw [loweredLevel,loweredLevel,h])
  intro x hx
  have h := closure_mono hs hx
  refine ⟨(hb h).1,?_⟩
  apply interior_maximal (t := {y | 0 < score u v M β y} ∩
    interior {y | level u v c M β f n y = b}) _
    ((isOpen_lt continuous_const (score_lip _ _ _ _).continuous).inter isOpen_interior)
  · exact ⟨d.pos.trans_le (ht h),(hb h).2⟩
  · intro y hy
    have he : level u v c M β f n y = b := interior_subset hy.2
    change loweredLevel _ _ _ _ _ _ _ y = _
    rw [loweredLevel,d.flat hy.1.le,he]

theorem lowered_error (hβ : 0 < β) (hl : β ≤ u) (hr : β ≤ L-v)
    (hn : M ≤ n*β) :
    (∫ x, |f x - loweredLevel u v c M β f n x|) ≤ β * (L + 6*M) := by
  let E := fun x => |f x - level u v c M β f n x|
  let F := fun x => |f x - loweredLevel u v c M β f n x|
  let J := (Icc 0 L).indicator (fun _ => β/2)
  have hu (x : ℝ) (hx : x ∉ Icc 0 L) : F x = 0 := by
    have h := d.support hβ hl hr 0 hx
    rw [level_zero] at h
    have ht := le_antisymm (d.lowered_le hβ n x) (h ▸
      (show base u v c M β f x ≤ loweredLevel u v c M β f n x from le_max_left _ _))
    simp [F,ht]
  have hi : Integrable E := by
    apply (d.lip.continuous.sub (level_lip d.lip u v c M β n).continuous).abs.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := 0) (b := L))
    intro x hx
    exact by_contra fun he => hx (by simp [d.support hβ hl hr n he])
  have hj : Integrable F := by
    apply (d.lip.continuous.sub (d.lowered_lip β n).continuous).abs.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := 0) (b := L))
    exact fun x hx => by_contra fun he => hx (hu x he)
  have hJ : Integrable J :=
    (integrableOn_const (C := β/2) (by simp : volume (Icc 0 L) ≠ ⊤)).integrable_indicator
      measurableSet_Icc
  have he : F ≤ E+J := by
    intro x
    rw [Pi.add_apply]
    by_cases hx : x ∈ Icc 0 L
    · rw [show J x = β/2 from indicator_of_mem hx _]
      unfold F E
      rw [abs_of_nonneg (sub_nonneg.mpr (d.lowered_le hβ n x))]
      linarith only [le_abs_self (f x - level u v c M β f n x),
        show level u v c M β f n x - β/2 ≤ loweredLevel u v c M β f n x from le_max_right _ _]
    rw [hu x hx,show J x = 0 from indicator_of_notMem hx _,add_zero]
    exact abs_nonneg _
  have hL := (d.left.trans_le d.middle).trans d.right
  refine (integral_mono hj (hi.add hJ) he).trans ?_
  rw [integral_add' hi hJ]
  unfold J
  rw [integral_indicator_const _ measurableSet_Icc,Measure.real_def,Real.volume_Icc,sub_zero,
    ENNReal.toReal_ofReal hL.le,smul_eq_mul]
  unfold E
  linarith only [d.error hβ hl hr hn]

end Data
end UniqueCFT.Geometry.Pulse.Layer.Ramp
end
