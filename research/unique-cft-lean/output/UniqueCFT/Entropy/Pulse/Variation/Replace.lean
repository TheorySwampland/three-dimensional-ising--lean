module

public import UniqueCFT.Entropy.Pulse.Variation.Endpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A replacement with exactly the same final frame changes only the
marked intervals. The same local shape therefore gives the same two
physical rails when based at either original path. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Pulse PulseWord Set

variable {R h τ k : ℝ} (s : Speed R h τ k) {l p q r : Path} {x : ℝ} {f : Shape}

theorem curve_prefix (l v : Path) (i : Bool) (hx : x ≤ offset R h τ k l i) :
    curve s (l++v) i x = curve s l i x := by
  obtain ⟨t,rfl⟩ := (axis s l i).surjective x
  rw [← axis_end s,(axis s l i).le_iff_le] at hx
  obtain ⟨hb,hc⟩ := before k v s.step s.shoulder s.short
    ((sub_nonpos.mpr hx).trans (mul_pos s.shoulder s.step).le)
  have he : axis s l i t = axis s (l++v) i t := by
    rw [axis_apply,axis_apply,pathBend_append,hb,add_zero]
  conv_lhs => rw [he,curve_axis,pathDrift_append,pathBend_append,hb,hc,add_zero,add_zero]
  exact (curve_axis s l i t).symm

theorem curve_suffix {w v : Path} (he : Path.endpoint w = Path.endpoint v)
    (r : Path) (i : Bool) (hx : offset R h τ k w i ≤ x) :
    curve s (w++r) i x = curve s (v++r) i x := by
  obtain ⟨t,rfl⟩ := (axis s (w++r) i).surjective x
  rw [← axis_mark s w r i,(axis s (w++r) i).le_iff_le] at hx
  have hd : duration h w = duration h v := by rw [duration,duration,he]
  obtain ⟨hb,hc⟩ := after k w s.step s.shoulder s.short
    ((sub_le_self _ (mul_pos s.shoulder s.step).le).trans hx)
  obtain ⟨hb',hc'⟩ := after k v s.step s.shoulder s.short
    ((sub_le_self _ (mul_pos s.shoulder s.step).le).trans (hd.symm.le.trans hx))
  have h₁ : pathBend h τ k (w++r) t = pathBend h τ k (v++r) t := by
    simp only [pathBend_append,hb,hb',endBend,he,hd]
  have h₂ : pathDrift h τ k (w++r) t = pathDrift h τ k (v++r) t := by
    simp only [pathDrift_append,hc,hc',endDrift,endBend,he,hd]
  have ha : axis s (w++r) i t = axis s (v++r) i t := by rw [axis_apply,axis_apply,h₁]
  rw [curve_axis,ha,curve_axis,h₁,h₂]

theorem replacement (he : Path.endpoint p = Path.endpoint q) (l r : Path) (i : Bool) (x : ℝ) :
    curve s (l++p++r) i x - curve s (l++q++r) i x =
      curve s p i (x - offset R h τ k l i) - curve s q i (x - offset R h τ k l i) := by
  rcases le_total x (offset R h τ k l i) with hx|hx
  · have hu := curve_near s he i
      (Or.inl ((sub_nonpos.mpr hx).trans (mul_pos s.shoulder s.step).le))
    rw [List.append_assoc,List.append_assoc,curve_prefix s _ _ i hx,curve_prefix s _ _ i hx,hu,
      sub_self,sub_self]
  rcases le_total (offset R h τ k (l++p) i) x with hu|hu
  · have hs : Path.endpoint (l++p) = Path.endpoint (l++q) := by
      rw [Path.endpoint_append,Path.endpoint_append,he]
    rw [curve_suffix s hs r i hu,sub_self]
    rw [offset_append] at hu
    exact (sub_eq_zero.mpr (curve_near s he i
      (Or.inr (by linarith only [hu,mul_pos s.shoulder s.step])))).symm
  rw [offset_append] at hu
  have ht : x - offset R h τ k l i ∈ Icc 0 (offset R h τ k p i) :=
    ⟨sub_nonneg.mpr hx,by linarith only [hu]⟩
  have hp := curve_segment s l p r i ht
  have hq := curve_segment s l q r i (by rwa [← offset_eq R h τ k he i] :
    x - offset R h τ k l i ∈ Icc 0 (offset R h τ k q i))
  rw [sub_add_cancel] at hp hq
  rw [hp,hq,add_sub_add_right_eq_sub]

theorem displaced_eq (he : Path.endpoint p = Path.endpoint q) (l r : Path) (f : Shape) :
    displaced s l p r f = displaced s l q r f := by
  funext i x
  rw [displaced,displaced]
  linarith only [replacement s he l r i x]

@[simp] theorem displaced_original (l p r : Path) :
    displaced s l p r (curve s p) = curve s (l++p++r) := by
  funext i x
  rw [displaced,sub_self,add_zero]

theorem displaced_other (he : Path.endpoint p = Path.endpoint q) (l r : Path) :
    displaced s l p r (curve s q) = curve s (l++q++r) := by
  rw [displaced_eq s he,displaced_original]

theorem displaced_mono (l p r : Path) : Monotone (displaced s l p r) := by
  intro f g hfg i x
  exact add_le_add_right (sub_le_sub (hfg i _) le_rfl) _

end UniqueCFT.Entropy.Pulse.Variation
end
