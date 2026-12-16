module

public import UniqueCFT.Entropy.Pulse.Variation.Lift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A pair of clipped profiles with one fixed rail. Every level of
either finite approximation lifts to the same physical deformation
family. The choice of the unchanged affine tails is common. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Pulse Geometry.Pulse.Layer Geometry.Pulse.Layer.Ramp PulseWord Set

variable {R h τ k : ℝ} {s : Speed R h τ k} {p q : Path}
    {i : Bool} {j m : Index s p q} {w z f : ℝ → ℝ} {a b t M γ β : ℝ}

structure Panel (m j : Index s p q) (i : Bool) (a b t M γ : ℝ) : Prop where
  endpoint : Path.endpoint p = Path.endpoint q
  mono : m ≤ j
  fixed : m.val (!i) = j.val (!i)
  margin : 0 < γ
  left : 0 < a - γ
  right : b + γ < offset R h τ k p i
  low : Data (offset R h τ k p i) a b t M (target m i)
  high : Data (offset R h τ k p i) a b t M (target j i)
  outside : ∀ x, x ∉ Ioo a b → m.val i x = j.val i x

theorem exists_panel (he : Path.endpoint p = Path.endpoint q)
    (hL : 0 < offset R h τ k p i) (hm : m ≤ j) (hf : m.val (!i) = j.val (!i)) :
    ∃ a b t M γ : ℝ, Panel m j i a b t M γ := by
  obtain ⟨a,b,t,M,γ,hγ,ha,hb,h₁,h₂,h₃⟩ := exists_data he i hL m j
  exact ⟨a,b,t,M,γ,he,hm,hf,hγ,ha,hb,h₁,h₂,h₃⟩

namespace Panel

variable (P : Panel m j i a b t M γ)

include P

theorem width : a-γ ≤ b+γ :=
  (sub_le_self _ P.margin.le).trans (P.low.middle.trans (le_add_of_nonneg_right P.margin.le))

theorem inside : Icc (a-γ) (b+γ) ⊆ Ioo 0 (offset R h τ k p i) :=
  fun _ hx => ⟨P.left.trans_le hx.1,hx.2.trans_lt P.right⟩

theorem clip_diff (x : ℝ) :
    target m i x - target j i x = m.val i x - j.val i x := by
  by_cases hx : x ∈ Icc 0 (offset R h τ k p i)
  · rw [target,target,clip_eq _ hx,clip_eq _ hx]
  have hh := lift_endpoint P.fixed (fun y hy => P.outside y fun h =>
    hy ⟨P.low.left.trans h.1,h.2.trans P.low.right⟩)
  have he := congrFun (congrFun hh i) x
  rw [lift_at] at he
  linarith only [he]

theorem agree (x : ℝ) (hx : x ∉ Ioo a b) : target m i x = target j i x :=
  sub_eq_zero.mp ((P.clip_diff x).trans (sub_eq_zero.mpr (P.outside x hx)))

theorem read_low : read j i (target m i) = m :=
  read_of_lift (lift_endpoint P.fixed (fun x hx => P.outside x fun h =>
    hx ⟨P.low.left.trans h.1,h.2.trans P.low.right⟩))

omit P in
theorem read_high : read j i (target j i) = j := read_of_lift (lift_original j i)

theorem admissible_level (he : f = target m i ∨ f = target j i)
    (hw : Band a b t γ f w ∧ w ≤ f) :
    Outward s p (lift j i w) ∨ Outward s q (lift j i w) := by
  apply lift_admissible P.endpoint P.left P.right hw.1.lip
  · refine hw.2.trans ?_
    rcases he with rfl|rfl
    · exact fun _ => P.mono i _
    · exact le_rfl
  · intro x hx
    rw [hw.1.agree _ hx]
    rcases he with rfl|rfl
    · exact P.agree x fun hh => hx
        ⟨by linarith only [P.margin,hh.1],by linarith only [P.margin,hh.2]⟩
    · rfl

theorem read_level (he : f = target m i ∨ f = target j i)
    (hw : Band a b t γ f w ∧ w ≤ f) :
    (read j i w).val = lift j i w := read_val (P.admissible_level he hw)

theorem level_at (he : f = target m i ∨ f = target j i)
    (hw : Band a b t γ f w ∧ w ≤ f) {x : ℝ}
    (hx : x ∈ Icc 0 (offset R h τ k p i)) :
    (read j i w).val i x = w x := by
  rw [P.read_level he hw,lift_at,target,clip_eq _ hx]
  ring

theorem level_le (he : f = target m i ∨ f = target j i)
    (hw : Band a b t γ f w ∧ w ≤ f) :
    read j i w ≤ read j i f := by
  have ht : (read j i f).val = lift j i f := by
    rcases he with rfl|rfl
    · rw [P.read_low]
      exact (lift_endpoint P.fixed (fun x hx => P.outside x fun h =>
        hx ⟨P.low.left.trans h.1,h.2.trans P.low.right⟩)).symm
    · rw [read_high,lift_original]
  change (read j i w).val ≤ (read j i f).val
  rw [P.read_level he hw,ht]
  exact lift_mono j i hw.2

theorem endpoint_fixed (he : f = target m i ∨ f = target j i) :
    (read j i f).val (!i) = j.val (!i) := by
  rcases he with rfl|rfl
  · rw [P.read_low,P.fixed]
  · rw [read_high]

theorem difference (he : f = target m i ∨ f = target j i)
    (hw : Band a b t γ f w ∧ w ≤ f) (x : ℝ) :
    (read j i f).val i x - (read j i w).val i x = f x - w x := by
  rw [P.read_level he hw,lift_at]
  rcases he with rfl|rfl
  · rw [P.read_low]
    linarith only [P.clip_diff x]
  · rw [read_high]
    ring

theorem level_inside (he : f = target m i ∨ f = target j i)
    (hw : Band a b t γ f w ∧ w ≤ f) :
    Inside j i (a-γ) (b+γ) t (read j i w) := by
  refine ⟨(P.level_le he hw).trans ?_,?_,?_,fun x hx => ?_⟩
  · rcases he with rfl|rfl
    · rw [P.read_low]; exact P.mono
    · rw [read_high]
  · rw [P.read_level he hw,lift_fixed]
  · intro x hx
    have hh := P.difference he hw x
    rw [hw.1.agree x hx,sub_self] at hh
    rw [← sub_eq_zero.mp hh]
    rcases he with rfl|rfl
    · rw [P.read_low]
      exact P.outside x fun h => hx
        ⟨by linarith only [P.margin,h.1],by linarith only [P.margin,h.2]⟩
    · rw [read_high]
  · rw [P.level_at he hw (Ioo_subset_Icc_self (P.inside hx))]
    exact hw.1.lower x

theorem single (he : f = target m i ∨ f = target j i)
    (hw : Band a b t γ f w ∧ w ≤ f) (hz : Band a b t γ f z ∧ z ≤ f)
    (hs : Single (offset R h τ k p i) β w z) :
    Single (offset R h τ k p i) β ((read j i w).val i) ((read j i z).val i) := by
  apply single_of_clipped hs _ (fun _ hx => P.level_at he hw hx)
  intro x
  linarith only [P.difference he hw x,P.difference he hz x]

end Panel
end UniqueCFT.Entropy.Pulse.Variation
end
