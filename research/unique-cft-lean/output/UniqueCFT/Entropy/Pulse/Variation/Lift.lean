module

public import UniqueCFT.Entropy.Pulse.Variation.Clip
public import UniqueCFT.Entropy.Pulse.Variation.Step
public import UniqueCFT.Entropy.Pulse.Variation.Restore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Restore the affine exterior of a clipped interval. The same map
acts in both placements. For a downward change the resulting profile
is automatically an index of the physical deformation family. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Pulse Geometry.Pulse.Layer Geometry.Pulse.Layer.Ramp PulseWord Set

variable {R h τ k : ℝ} {s : Speed R h τ k} {p q : Path}
    {i : Bool} {j m : Index s p q} {w z : ℝ → ℝ} {a b : ℝ}

theorem lip (j : Index s p q) (i : Bool) : Lip (j.val i) :=
  j.property.elim (fun f => f.lip i) (fun g => g.lip i)

def target (j : Index s p q) (i : Bool) : ℝ → ℝ :=
  clip (offset R h τ k p i) (j.val i)

def lift (j : Index s p q) (i : Bool) (w : ℝ → ℝ) : Shape :=
  fun side x => if side = i then j.val i x + (w x - target j i x) else j.val side x

theorem lift_at (j : Index s p q) (i : Bool) (w : ℝ → ℝ) (x : ℝ) :
    lift j i w i x = j.val i x + (w x - target j i x) := by simp [lift]

theorem lift_fixed (j : Index s p q) (i : Bool) (w : ℝ → ℝ) :
    lift j i w (!i) = j.val (!i) := by
  funext x
  cases i <;> simp [lift]

theorem lift_mono (j : Index s p q) (i : Bool) : Monotone (lift j i) := by
  intro w z hw t x
  by_cases ht : t = i
  · subst t
    rw [lift_at,lift_at]
    exact add_le_add_right (sub_le_sub (hw x) le_rfl) _
  · simp [lift,ht]

theorem lift_original (j : Index s p q) (i : Bool) :
    lift j i (target j i) = j.val := by
  funext t x
  by_cases ht : t = i
  · subst t
    rw [lift_at,sub_self,add_zero]
  · simp [lift,ht]

theorem lift_endpoint (hf : m.val (!i) = j.val (!i))
    (hz : ∀ x, x ∉ Ioo 0 (offset R h τ k p i) → m.val i x = j.val i x) :
    lift j i (target m i) = m.val := by
  funext t
  by_cases ht : t = i
  · subst t
    funext x
    rw [lift_at]
    by_cases hx : x ∈ Icc 0 (offset R h τ k p i)
    · rw [target,target,clip_eq _ hx,clip_eq _ hx]
      ring
    · have he : max 0 (min (offset R h τ k p i) x) ∉ Ioo 0 (offset R h τ k p i) := by
        intro hn
        have h₁ := lt_of_le_of_lt (le_max_right _ _) hn.2
        have h₂ : 0 < min (offset R h τ k p i) x := (lt_max_iff.mp hn.1).resolve_left (lt_irrefl _)
        exact hx ⟨(lt_min_iff.mp h₂).2.le,((min_lt_iff.mp h₁).resolve_left (lt_irrefl _)).le⟩
      rw [hz x (fun h => hx (Ioo_subset_Icc_self h)),target,target,clip,clip,hz _ he,
        sub_self,add_zero]
  have hn : t = !i := by cases t <;> cases i <;> simp_all only [Bool.not_true,Bool.not_false,not_true_eq_false]
  rw [hn,lift_fixed,hf]

theorem lift_admissible (he : Path.endpoint p = Path.endpoint q)
    (ha : 0 < a) (hb : b < offset R h τ k p i)
    (hl : Lip w) (hm : w ≤ target j i) (hz : ∀ x, x ∉ Icc a b → w x = target j i x) :
    Outward s p (lift j i w) ∨ Outward s q (lift j i w) := by
  have lip' (t : Bool) : Lip (lift j i w t) := by
    by_cases ht : t = i
    · subst t
      rw [funext (lift_at j i w)]
      exact (lip j i).add (hl.sub (clip_lip _ (lip j i)))
    · have he : lift j i w t = j.val t := by funext x; simp [lift,ht]
      rw [he]
      exact lip j t
  have hle : lift j i w ≤ j.val := (lift_mono j i hm).trans_eq (lift_original j i)
  have aux (v : Path) (hv : Outward s v j.val)
      (heq : offset R h τ k p i = offset R h τ k v i) : Outward s v (lift j i w) := by
    refine ⟨lip',hle.trans hv.le,fun t => ?_⟩
    by_cases ht : t = i
    · subst t
      obtain ⟨η,hη,hv⟩ := hv.near i
      let L := offset R h τ k v i
      let ε := min η (min (a/2) ((L-b)/2))
      have hu : b < L := hb.trans_eq heq
      have hε : 0 < ε := lt_min hη (lt_min (half_pos ha) (half_pos (sub_pos.mpr hu)))
      have h₁ : ε ≤ η := min_le_left _ _
      have h₂ : ε ≤ a/2 := min_le_of_right_le (min_le_left _ _)
      have h₃ : ε ≤ (L-b)/2 := min_le_of_right_le (min_le_right _ _)
      refine ⟨ε,hε,fun x hx => ?_⟩
      have hxo : x ∉ Icc a b := by
        intro hx'
        change x ≤ ε ∨ L-ε ≤ x at hx
        rcases hx with hh|hh
        · linarith only [hh,hx'.1,h₂,ha]
        · linarith only [hh,hx'.2,h₃,hu]
      rw [lift_at,hz _ hxo,sub_self,add_zero]
      exact hv x (hx.imp (fun h => h.trans h₁) (fun h => by linarith only [h,h₁]))
    · simpa only [lift,ite_eq_right ht] using hv.near t
  exact j.property.imp (fun hj => aux p hj rfl) (fun hj => aux q hj (offset_eq R h τ k he i))

open Classical in
def read (j : Index s p q) (i : Bool) (w : ℝ → ℝ) : Index s p q :=
  if hw : Outward s p (lift j i w) ∨ Outward s q (lift j i w) then ⟨lift j i w,hw⟩ else j

theorem read_val (hw : Outward s p (lift j i w) ∨ Outward s q (lift j i w)) :
    (read j i w).val = lift j i w := by rw [read,dite_eq_left hw]

theorem read_of_lift (h : lift j i w = m.val) : read j i w = m := by
  have hw : Outward s p (lift j i w) ∨ Outward s q (lift j i w) := h.symm ▸ m.property
  exact Subtype.ext ((read_val hw).trans h)

end UniqueCFT.Entropy.Pulse.Variation
end
