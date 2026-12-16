module

public import UniqueCFT.Entropy.Kosaki.Kaplansky.Clip
public import UniqueCFT.Entropy.Kosaki.Kaplansky.Strong
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-!
# Strong-star control of the bounded transform

The graph projection gives a two-vector estimate for the transformed
operator with no operator norm of the approximant in its right-hand side.
Applying it to the adjoints gives the other half of strong-star recovery.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki.Kaplansky

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem clip_solve (a : H →L[ℝ] H) (v : H) : clip a (v + (star a) (a v)) = a v := by
  rw [clip_apply, solve a v]

theorem clip_pull (a : H →L[ℝ] H) (v : H) :
    clip a ((star a) v) = a (clip (star a) v) := by
  have he := normal (star a) v
  rw [star_star] at he
  rw [clip_apply]
  congr 1
  suffices hv : clip (star a) v + (star a) (a (clip (star a) v)) = (star a) v by
    rw [← hv, solve]
  have hf := congrArg (fun z => (star a) z) he
  rw [map_add, ← clip_apply] at hf
  exact hf

theorem clip_base (a : H →L[ℝ] H) (v w : H) :
    clip a (v + (star a) w) = w + base (star a) (a v - w) := by
  have h₁ := clip_solve a v
  rw [map_add] at h₁
  have h₂ := normal (star a) (a v - w)
  rw [star_star, ← clip_pull, map_sub (star a), map_sub (clip a)] at h₂
  rw [map_add, eq_sub_iff_add_eq.mpr h₂, eq_sub_iff_add_eq'.mpr h₁]
  abel

theorem clip_sub (a b : H →L[ℝ] H) (x : H) :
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

theorem clip_dist (a b : H →L[ℝ] H) (x : H) :
    dist (clip b x) (clip a x) ≤
      dist (b (base a x)) (a (base a x)) +
        dist ((star a) (clip a x)) ((star b) (clip a x)) := by
  simp only [dist_eq_norm, clip_sub]
  apply (norm_add_le _ _).trans
  apply add_le_add (base_norm _ _)
  simpa only [one_mul] using (clip b).le_of_opNorm_le ((clip_norm b).trans (by norm_num : (1:ℝ)/2 ≤ 1))
    ((star a) (clip a x) - (star b) (clip a x))

theorem exists_close_clip {S : StarSubalgebra ℝ (H →L[ℝ] H)} {a : H →L[ℝ] H}
    (ha : a ∈ (S : Set (H →L[ℝ] H)).centralizer.centralizer)
    (w : Finset H) {ε : ℝ} (hε : 0 < ε) :
    ∃ b ∈ S, ∀ x ∈ w, Near (clip a) (clip b) x ε := by
  classical
  let v := (w.image (base a) ∪ w.image (clip a)) ∪
    (w.image (base (star a)) ∪ w.image (clip (star a)))
  obtain ⟨b,hb,hv⟩ := exists_close ha v (half_pos hε)
  refine ⟨b,hb,fun x hx => ?_⟩
  have h₁ := hv _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem (base a) hx)))
  have h₂ := hv _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (clip a) hx)))
  have h₃ := hv _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem (base (star a)) hx)))
  have h₄ := hv _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (clip (star a)) hx)))
  constructor
  · rw [dist_comm]
    refine (clip_dist a b x).trans_lt ?_
    rw [dist_comm (b _)]
    exact (add_lt_add h₁.1 h₂.2).trans_eq (add_halves _)
  · rw [← clip_star, ← clip_star, dist_comm]
    refine (clip_dist (star a) (star b) x).trans_lt ?_
    rw [dist_comm ((star b) _), star_star, star_star]
    exact (add_lt_add h₃.2 h₄.1).trans_eq (add_halves _)

end UniqueCFT.Entropy.Kosaki.Kaplansky
end
