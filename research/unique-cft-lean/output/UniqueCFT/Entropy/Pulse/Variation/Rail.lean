module

public import UniqueCFT.Entropy.Pulse.Variation.Index
import Mathlib.Tactic.Linarith

/-! Every local outward change gives a guarded global pair. The two
profiles need not be realized by a single interpolating disk path.
They retain the original positive separation margin. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Pulse Geometry.Pulse.Layer PulseWord Set

structure Admissible (R L : ℝ) (g : Shape) : Prop where
  pos : 0 < R
  length : 0 ≤ L
  lip : ∀ i, Lip (g i)
  near : ∃ ε : ℝ, 0 < ε ∧ ∀ x, x ≤ ε ∨ L - ε ≤ x → g true x = 0 ∧ -g false x = 2*R
  gap : ∀ x y, 2*R ≤ -g false y - g true x + (x-y)^2/(2*R)

variable {R h τ k L : ℝ} {s : Speed R h τ k} {l p q r : Path} {f g : Shape}

theorem Admissible.out (d : Admissible R L g) (x : ℝ) (hx : x ∉ Ioo 0 L) :
    g true x = 0 ∧ -g false x = 2*R := by
  obtain ⟨ε,hε,he⟩ := d.near
  apply he
  by_contra! hn
  exact hx ⟨hε.trans hn.1,by linarith only [hn.2,hε]⟩

def Admissible.pair (d : Admissible R L g) : Rails.GuardedPair (2*R) L := by
  refine ⟨⟨g true,-g false,mul_pos two_pos d.pos,d.length,(d.lip _).continuous,
    (d.lip _).continuous.neg,fun x hx => (d.out x hx).1,fun x hx => (d.out x hx).2,
    2*R,mul_pos two_pos d.pos,d.gap⟩,d.lip true,?_,d.near⟩
  change Lip (-g false)
  simpa only [Pi.neg_def,zero_sub] using (Lip.const (0:ℝ)).sub (d.lip false)

theorem Outward.admissible (hf : Outward s p f) (hw : Path.Straight (l++p++r)) :
    Admissible R (duration h (l++p++r)) (displaced s l p r f) where
  pos := s.radius
  length := duration_nonneg s.step.le _
  lip i := by
    have hs : Lip (fun x => (f i (x - offset R h τ k l i) -
        curve s p i (x - offset R h τ k l i))) := by
      obtain ⟨C,hC⟩ := (hf.lip i).sub (curve_lip s p i)
      refine ⟨C,fun x y => ?_⟩
      simpa only [sub_sub_sub_cancel_right] using
        hC (x - offset R h τ k l i) (y - offset R h τ k l i)
    exact (curve_lip s _ i).add hs
  near := by
    have H (i : Bool) : ∃ ε : ℝ, 0 < ε ∧ ∀ x, x ≤ ε ∨ duration h (l++p++r)-ε ≤ x →
        displaced s l p r f i x = curve s (l++p++r) i x := by
      obtain ⟨η,hη,hh⟩ := hf.near_displaced l r i
      have h₁ := offset_nonneg s l i
      have h₂ : offset R h τ k (l++p) i ≤ duration h (l++p++r) := by
        obtain ⟨m,hm⟩ := hw
        have ht : offset R h τ k (l++p++r) i = duration h (l++p++r) := by
          rw [offset,endBend,hm]
          simp [Path.coords,Path.horizontal]
        rw [← ht,offset_append R h τ k (l++p) r i]
        exact le_add_of_nonneg_right (offset_nonneg s r i)
      exact ⟨η,hη,fun x hx => hh x (hx.imp (fun e => by linarith only [e,h₁])
        (fun e => by linarith only [e,h₂]))⟩
    obtain ⟨u,hu,hh⟩ := H true
    obtain ⟨v,hv,hl⟩ := H false
    refine ⟨min (τ*h) (min u v),lt_min (mul_pos s.shoulder s.step) (lt_min hu hv),fun x hx => ?_⟩
    have hs (a : ℝ) (ha : min (τ*h) (min u v) ≤ a) :
        x ≤ a ∨ duration h (l++p++r)-a ≤ x :=
      hx.imp (fun e => e.trans ha) (fun e => by linarith only [e,ha])
    rw [hh _ (hs u (min_le_of_right_le (min_le_left _ _))),
      hl _ (hs v (min_le_of_right_le (min_le_right _ _))),
      curve_true,curve_false,Pi.neg_apply,neg_neg]
    exact (hs _ (min_le_left _ _)).elim (s.profiles_before _) (s.profiles_after hw)
  gap x y := by
    have hm := displaced_mono s l p r hf.le
    rw [displaced_original] at hm
    have hu := hm true x
    have hl := neg_le_neg (hm false y)
    rw [curve_false,Pi.neg_apply,neg_neg] at hl
    exact (s.profile_gap _ x y).trans (add_le_add_left (sub_le_sub hl hu) _)

theorem other_straight (he : Path.endpoint p = Path.endpoint q)
    (hw : Path.Straight (l++p++r)) : Path.Straight (l++q++r) := by
  obtain ⟨m,hm⟩ := hw
  exact ⟨m,(Path.endpoint_wrap he l r).symm.trans hm⟩

theorem admissible (he : Path.endpoint p = Path.endpoint q)
    (hw : Path.Straight (l++p++r)) (j : Index s p q) :
    Admissible R (duration h (l++p++r)) (displaced s l p r j.val) := by
  rcases j.property with hf|hf
  · exact hf.admissible hw
  · rw [displaced_eq s he,duration,Path.endpoint_wrap he l r]
    exact hf.admissible (other_straight he hw)

def pair (he : Path.endpoint p = Path.endpoint q) (hw : Path.Straight (l++p++r))
    (j : Index s p q) : Rails.GuardedPair (2*R) (duration h (l++p++r)) :=
  (admissible he hw j).pair

theorem placed (he : Path.endpoint p = Path.endpoint q)
    (hw : Path.Straight (l++p++r)) (j : Index s p q) :
    Placed s l p r j.val (pair he hw j).val := ⟨rfl,neg_neg _⟩

theorem pair_mono (he : Path.endpoint p = Path.endpoint q)
    (hw : Path.Straight (l++p++r)) : Monotone (pair (s := s) he hw) := by
  intro i j hij
  have hm := displaced_mono s l p r (show i.val ≤ j.val from hij)
  exact ⟨hm true,neg_le_neg (hm false)⟩

end UniqueCFT.Entropy.Pulse.Variation
end
