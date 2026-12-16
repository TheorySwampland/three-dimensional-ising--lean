module

public import UniqueCFT.Entropy.Inner.Polygon.Enlarge
public import UniqueCFT.Entropy.TubeStrip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Full rectangular wings and their finite-length gap, including
the exact splitting law and arbitrary translation of the middle strip. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon

open MeasureTheory Set Filter Metric
open scoped Topology



/-- A horizontal rectangle at height c and with half-width q. -/
def slab (c q a b : ℝ) : Set ℂ :=
  {z : ℂ | c-q < z.im ∧ z.im < c+q ∧ a < z.re ∧ z.re < b}

/-- Information across a middle strip of length l, measured on two
full wings of lengths u and v. -/
def stripWing (S : Finset Site → ℝ) (q l u v : ℝ) :=
  stripCost S (2*q) (l+u) + stripCost S (2*q) (l+v) -
    stripCost S (2*q) l - stripCost S (2*q) (l+u+v)

variable {S : Finset Site → ℝ} {c q a b x y u v : ℝ} {z : ℂ}

theorem mem_slab : z ∈ slab c q a b ↔
    c-q < z.im ∧ z.im < c+q ∧ a < z.re ∧ z.re < b := Iff.rfl

theorem slab_zero (q a b : ℝ) : slab 0 q a b = strip q a b := by
  ext z
  simp only [mem_slab,mem_strip,abs_lt,zero_sub,zero_add,and_assoc]

theorem window_slab (c q a b : ℝ) : Window (slab c q a b) := by
  refine ⟨((isOpen_lt continuous_const Complex.continuous_im).inter
    ((isOpen_lt Complex.continuous_im continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)))).measurableSet,
    (window_strip (max (q-c) (c+q)) a b).bounded.subset ?_⟩
  rintro z ⟨ha,hb,hz⟩
  exact ⟨abs_lt.mpr ⟨by linarith only [ha,le_max_left (q-c) (c+q)],
    hb.trans_le (le_max_right _ _)⟩,hz⟩

theorem average_slab (ht : TranslationInvariant S) (c q a b : ℝ) :
    average S (slab c q a b) = stripCost S (2*q) (b-a) := by
  apply average_translate ht (window_strip _ _ _) (window_slab _ _ _ _) (⟨-a,-c⟩ : ℂ)
  intro z
  simp only [mem_slab,mem_strip,Complex.add_re,Complex.add_im,abs_lt,
    mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  constructor
  · rintro ⟨ha,hb,hx,hy⟩
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · rintro ⟨⟨ha,hb⟩,hx,hy⟩
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem slab_union (ha : x ≤ a) (hab : a < b) (hb : b ≤ y) (c q : ℝ) :
    slab c q x b ∪ slab c q a y = slab c q x y := by
  ext z
  simp only [mem_union,mem_slab]
  grind

theorem slab_inter (ha : x ≤ a) (hb : b ≤ y) (c q : ℝ) :
    slab c q x b ∩ slab c q a y = slab c q a b := by
  ext z
  simp only [mem_inter_iff,mem_slab]
  grind

theorem slab_gap (ht : TranslationInvariant S) (ha : x ≤ a) (hab : a < b)
    (hb : b ≤ y) (c q : ℝ) :
    wingGap S (slab c q x b) (slab c q a y) = stripWing S q (b-a) (a-x) (y-b) := by
  rw [wingGap,slab_union ha hab hb,slab_inter ha hb]
  simp only [average_slab ht,stripWing,show b-a+(a-x)=b-x by ring,
    show b-a+(y-b)=y-a by ring,show b-x+(y-b)=y-x by ring]

theorem stripWing_split (S : Finset Site → ℝ) (q l u v w : ℝ) :
    stripWing S q l u (v+w) = stripWing S q l u v + stripWing S q (l+v) u w := by
  unfold stripWing
  rw [← add_assoc, ← add_assoc,add_right_comm l v u]
  ring


end UniqueCFT.Entropy.Sweep.Inner.Polygon
end
