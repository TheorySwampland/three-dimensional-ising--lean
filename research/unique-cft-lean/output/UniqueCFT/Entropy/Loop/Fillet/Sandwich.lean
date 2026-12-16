module

public import UniqueCFT.Entropy.Loop.Fillet.Column
import Mathlib.Tactic.Linarith

/-! The remote column pressure lies between the pressures of two
platforms with the same left end. Translating the shorter platform
also moves the observation rectangle. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Fillet

open Set MeasureTheory Filter TwoSided

variable {S : Finset Site → ℝ} {M : ℝ} {C A B : Set ℂ}
    {f : ℝ → ℝ → ℝ} {a b l q H R d e x y T : ℝ}

theorem pressure_order (hs : Submodular S) (hm : SiteBound S M) (he : ExteriorDecay S)
    (hc : Window C) (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hu : A ∩ C ⊆ B) (z : ℂ) : cutPressure S C B z ≤ cutPressure S C A z := by
  have hl : A ∩ C ⊆ B ∩ C := subset_inter hu inter_subset_right
  have hr : Bᶜ ∩ C ⊆ Aᶜ ∩ C := fun _ h => ⟨fun h' => h.1 (hu ⟨h',h.2⟩),h.2⟩
  rw [cutPressure,cutPressure,
    ←finite_pressure hs hm he (clip_window hc ha),←finite_pressure hs hm he (clip_window hc hb),
    ←finite_pressure hs hm he (clip_window hc ha.compl),
    ←finite_pressure hs hm he (clip_window hc hb.compl)]
  exact div_le_div_of_nonneg_right (sub_le_sub
    (pressure_antitone hs hm (ha.inter hc.measurable) (hb.inter hc.measurable) hl _)
    (pressure_antitone hs hm (hb.compl.inter hc.measurable) (ha.compl.inter hc.measurable) hr _))
    two_pos.le

def inset (l R y : ℝ) := {z : ℂ | z.im < 0 ∨ (-l < z.re ∧ z.re < -R ∧ z.im < y)}

theorem inset_measurable (l R y : ℝ) : MeasurableSet (inset l R y) :=
  (measurableSet_lt Complex.measurable_im measurable_const).union
    ((measurableSet_lt measurable_const Complex.measurable_re).inter
      ((measurableSet_lt Complex.measurable_re measurable_const).inter
        (measurableSet_lt Complex.measurable_im measurable_const)))

theorem shifted_P (hs : Submodular S) (hm : SiteBound S M) (he : ExteriorDecay S)
    (l q H R y x : ℝ) :
    P S (l-R) (q+R) H y (x+R) = cutPressure S (W l q H) (inset l R y) (Complex.mk x y) := by
  have h₀ (w : ℂ) : w + (R:ℂ) ∈ W (l-R) (q+R) H ↔ w ∈ W l q H := by
    simp only [W,mem_ofPred,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
      add_zero,add_lt_add_iff_right,show -(l-R) = -l+R by ring]
  have h₁ (w : ℂ) : w + (R:ℂ) ∈ platform (l-R) y ↔ w ∈ inset l R y := by
    simp only [platform,inset,mem_ofPred,Complex.add_re,Complex.add_im,Complex.ofReal_re,
      Complex.ofReal_im,add_zero,show -(l-R) = -l+R by ring,add_lt_add_iff_right,
      show w.re + R < 0 ↔ w.re < -R by constructor <;> intro h <;> linarith only [h]]
  have hw := window_W l q H
  have hw' := window_W (l-R) (q+R) H
  have ha := inset_measurable l R y
  have hb := measurable_platform (l-R) y
  rw [P,cutPressure,cutPressure,
    ←finite_pressure hs hm he (clip_window hw ha),←finite_pressure hs hm he (clip_window hw' hb),
    ←finite_pressure hs hm he (clip_window hw ha.compl),
    ←finite_pressure hs hm he (clip_window hw' hb.compl),
    show Complex.mk (x+R) y = Complex.mk x y + (R:ℂ) by apply Complex.ext <;> simp]
  rw [pressure_translate (A := inset l R y ∩ W l q H) S (R:ℂ)
      (fun w => and_congr (h₁ w) (h₀ w)),
    pressure_translate (A := (inset l R y)ᶜ ∩ W l q H) S (R:ℂ)
      (fun w => and_congr (not_congr (h₁ w)) (h₀ w))]

structure Plateau (f : ℝ → ℝ → ℝ) (a b R d e : ℝ) : Prop extends Path f a b where
  lower : ∀ t ∈ Icc a b, ∀ x, 0 ≤ f t x
  zero : ∀ t ∈ Icc a b, ∀ x, 0 ≤ x → f t x = 0
  flat : ∀ t ∈ Icc a b, ∀ x, x ≤ -R → f t x = f t (-R)
  top : ∀ t ∈ Icc a b, ∀ x, f t x ≤ f t (-R)
  first : f a (-R) = d
  last : f b (-R) = e

namespace Plateau

variable (h : Plateau f a b R d e)
include h

theorem rise_le : d ≤ e := by rw [←h.first,←h.last]; exact h.ends _

theorem bounds (x : ℝ) : 0 ≤ f a x ∧ f b x ≤ e := by
  refine ⟨h.lower _ (left_mem_Icc.mpr h.order) _,?_⟩
  exact (h.top _ (right_mem_Icc.mpr h.order) _).trans_eq h.last

theorem distant (hx : x ≤ -R) : f a x = d ∧ f b x = e :=
  ⟨(h.flat _ (left_mem_Icc.mpr h.order) _ hx).trans h.first,
    (h.flat _ (right_mem_Icc.mpr h.order) _ hx).trans h.last⟩

theorem sandwich (hs : Submodular S) (hm : SiteBound S M) (he : ExteriorDecay S)
    (q H : ℝ) (hR : 0 < R) (hx : x ∈ Ioc (-l) (-R)) (hy : y ∈ Ico d e) :
    P S l q H y x ≤ incoming S f a b l q H (Complex.mk x y) ∧
    incoming S f a b l q H (Complex.mk x y) ≤ P S (l-R) (q+R) H y (x+R) := by
  have hz : Complex.mk x y ∈ band f a b l := by
    refine ⟨⟨hx.1,hx.2.trans_lt (neg_neg_of_pos hR)⟩,?_⟩
    change y ∈ Ico (f a x) (f b x)
    rw [(h.distant hx.2).1,(h.distant hx.2).2]
    exact hy
  let t := entry f a b l (Complex.mk x y)
  have ht : t ∈ Icc a b := (h.entry_mem hz).1
  have hy' : f t (-R) = y := (h.flat _ ht _ hx.2).symm.trans (h.entry_mem hz).2
  rw [shifted_P hs hm he]
  constructor
  · apply pressure_order hs hm he (window_W _ _ _) (h.toPath.below t)
      (measurable_platform _ _)
    rintro w ⟨hw,hW⟩
    change w.im < f t w.re at hw
    by_cases hx' : 0 ≤ w.re
    · exact Or.inl (hw.trans_eq (h.zero _ ht _ hx'))
    exact Or.inr ⟨hW.1,lt_of_not_ge hx',hw.trans_le ((h.top _ ht _).trans_eq hy')⟩
  apply pressure_order hs hm he (window_W _ _ _) (inset_measurable _ _ _) (h.toPath.below t)
  rintro w ⟨hw,_⟩
  change w.im < f t w.re
  rcases hw with hw|hw
  · exact hw.trans_le (h.lower _ ht _)
  rw [h.flat _ ht _ hw.2.1.le,hy']
  exact hw.2.2

end Plateau
end UniqueCFT.Entropy.Sweep.Shoulder.Fillet
end
