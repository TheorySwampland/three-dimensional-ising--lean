module

public import UniqueCFT.Geometry.Pulse.LayerPath
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A common lower platform for an interior replacement

Two profiles may have different endpoint heights. Lower both of them
to the same constant on the marked interval, using ramps of width at
most one mesh outside the interval. The first new layer starts at
least one mesh inside the flat part. At every subsequent stage the
new change has closure in the interior of a single flat level.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Layer.Ramp

open Set

def score (u v M β x : ℝ) := (M/β) * min (x-u) (v-x)

def base (u v c M β : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  min (f x) (c + max 0 (0 - score u v M β x))

def target (u v c M β : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  min (f x - c) (score u v M β x - M)

def level (u v c M β : ℝ) (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :=
  base u v c M β f x + stack β n (target u v c M β f x)

structure Data (L u v c M : ℝ) (f : ℝ → ℝ) : Prop where
  left : 0 < u
  middle : u ≤ v
  right : v < L
  pos : 0 < M
  lip : Lip f
  lower : ∀ x, c ≤ f x
  upper : ∀ x, f x ≤ c+M

variable {L u v c M β x : ℝ} {f g : ℝ → ℝ}

private theorem lip_mul (a : ℝ) (h : Lip f) : Lip (fun x => a*f x) := by
  obtain ⟨K,hk⟩ := h
  refine ⟨|a| * K,fun x y => ?_⟩
  rw [← mul_sub,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hk x y) (abs_nonneg _)

theorem score_lip (u v M β : ℝ) : Lip (score u v M β) :=
  lip_mul _ ((Lip.identity.sub (Lip.const u)).min ((Lip.const v).sub Lip.identity))

theorem base_lip (hf : Lip f) (u v c M β : ℝ) : Lip (base u v c M β f) :=
  hf.min ((Lip.const c).add ((Lip.const 0).max ((Lip.const 0).sub (score_lip _ _ _ _))))

theorem target_lip (hf : Lip f) (u v c M β : ℝ) : Lip (target u v c M β f) :=
  (hf.sub (Lip.const c)).min ((score_lip u v M β).sub (Lip.const M))

theorem level_lip (hf : Lip f) (u v c M β : ℝ) (n : ℕ) : Lip (level u v c M β f n) :=
  (base_lip hf _ _ _ _ _).add ((target_lip hf _ _ _ _ _).stack _ _)

@[simp] theorem level_zero (u v c M β : ℝ) (f : ℝ → ℝ) :
    level u v c M β f 0 = base u v c M β f := by
  funext x
  simp only [level,stack,add_zero]

namespace Data

variable (d : Data L u v c M f)

include d in
theorem flat (h : 0 ≤ score u v M β x) : base u v c M β f x = c := by
  rw [base, max_eq_left (sub_nonpos.mpr h), add_zero, min_eq_right (d.lower x)]

include d in
theorem score_pos (hβ : 0 < β) (hx : x ∈ Ioo u v) : 0 < score u v M β x :=
  mul_pos (div_pos d.pos hβ) (lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))

include d in
theorem base_eq (hβ : 0 < β) (e : Data L u v c M g)
    (he : ∀ x, x ∉ Ioo u v → f x = g x) : base u v c M β f = base u v c M β g := by
  funext y
  by_cases hy : y ∈ Ioo u v
  · have hu := (d.score_pos hβ hy).le
    rw [d.flat hu,e.flat hu]
  · rw [base,base,he _ hy]

include d in
theorem inside (hβ : 0 < β) (h : 0 < score u v M β x) : x ∈ Ioo 0 L := by
  have he := pos_of_mul_pos_right h (div_pos d.pos hβ).le
  obtain ⟨hl,hr⟩ := lt_min_iff.mp he
  exact ⟨d.left.trans (sub_pos.mp hl),(sub_pos.mp hr).trans d.right⟩

include d in
theorem raise (hβ : 0 < β) (n : ℕ) :
    Raise L β (level u v c M β f n) (level u v c M β f (n+1)) := by
  refine ⟨fun y => ?_,fun y => ?_,c+n*β,?_⟩
  · simp only [level,stack,← add_assoc]
    exact le_add_of_nonneg_right (ramp_bounds hβ _ _).1
  · simp only [level,stack,← add_assoc]
    exact add_le_add_right (ramp_bounds hβ _ _).2 _
  have ht := (target_lip d.lip u v c M β).continuous
  have hs := (score_lip u v M β).continuous
  have he : closure {y | level u v c M β f (n+1) y ≠ level u v c M β f n y} ⊆
      {y | n*β ≤ target u v c M β f y} := by
    apply closure_minimal _ (isClosed_le continuous_const ht)
    intro y hy
    exact le_of_not_gt fun hlt => hy (by rw [level,level,stack,ramp_zero hβ hlt.le, add_zero])
  refine he.trans fun y hy => ?_
  change (n:ℝ)*β ≤ target u v c M β f y at hy
  have hp : 0 < score u v M β y := by
    have hh := (mul_nonneg (Nat.cast_nonneg _) hβ.le).trans (hy.trans (min_le_right _ _))
    exact d.pos.trans_le (sub_nonneg.mp hh)
  refine ⟨d.inside hβ hp,?_⟩
  apply interior_maximal (t := {y | 0 < score u v M β y} ∩
    {y | (n:ℝ)*β - β/2 < target u v c M β f y}) _
    ((isOpen_lt continuous_const hs).inter (isOpen_lt continuous_const ht))
  · exact ⟨hp,(sub_lt_self _ (half_pos hβ)).trans_le hy⟩
  · intro z hz
    change level u v c M β f n z = _
    rw [level,d.flat hz.1.le,stack_full hβ hz.2.le]

end Data
end UniqueCFT.Geometry.Pulse.Layer.Ramp
end
