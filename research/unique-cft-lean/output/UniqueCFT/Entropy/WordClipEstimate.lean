module

public import UniqueCFT.Entropy.WordClip
import Mathlib.Tactic.Abel

/-!
# Strong-star control of the bounded transform

The graph projection gives a two-vector estimate for the transformed
operator with no operator norm of the approximant in its right-hand side.
Applying it to the adjoints gives the other half of strong-star recovery.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Double

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem clip_solve (a : H →L[ℂ] H) (v : H) : clip a (v + (star a) (a v)) = a v := by
  rw [clip_apply, solve a (v := v) rfl]

theorem clip_pull (a : H →L[ℂ] H) (v : H) :
    clip a ((star a) v) = a (clip (star a) v) := by
  have he := normal (star a) v
  rw [star_star] at he
  rw [clip_apply]
  congr 1
  apply solve
  have hf := congrArg (fun z => (star a) z) he
  rw [map_add, ← clip_apply] at hf
  exact hf

theorem clip_base (a : H →L[ℂ] H) (v w : H) :
    clip a (v + (star a) w) = w + base (star a) (a v - w) := by
  have h₁ := clip_solve a v
  rw [map_add] at h₁
  have h₂ := normal (star a) (a v - w)
  rw [star_star, ← clip_pull, map_sub (star a), map_sub (clip a)] at h₂
  rw [map_add, eq_sub_iff_add_eq.mpr h₂, eq_sub_iff_add_eq'.mpr h₁]
  abel

theorem clip_sub (a b : H →L[ℂ] H) (x : H) :
    clip b x - clip a x =
      base (star b) (b (base a x) - a (base a x)) +
        clip b ((star a) (clip a x) - (star b) (clip a x)) := by
  have h₁ := clip_base b (base a x) (clip a x)
  have h₂ := congrArg (clip b) (normal a x)
  rw [map_add] at h₁ h₂
  rw [← h₂, map_sub (clip b)]
  have he := eq_sub_iff_add_eq'.mpr h₁
  rw [he, clip_apply a x]
  abel

theorem clip_dist (a b : H →L[ℂ] H) (x : H) :
    dist (clip b x) (clip a x) ≤
      dist (b (base a x)) (a (base a x)) +
        dist ((star a) (clip a x)) ((star b) (clip a x)) := by
  simp only [dist_eq_norm, clip_sub]
  apply (norm_add_le _ _).trans
  apply add_le_add (base_norm _ _)
  simpa only [one_mul] using (clip b).le_of_opNorm_le (clip_norm b)
    ((star a) (clip a x) - (star b) (clip a x))

end UniqueCFT.Entropy.PulseWord.Algebra.Double
end
