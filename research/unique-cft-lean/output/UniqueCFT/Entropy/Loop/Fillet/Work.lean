module

public import UniqueCFT.Entropy.Loop.Fillet.ReferenceCost
public import UniqueCFT.Entropy.Loop.Fillet.CoreLimit
import Mathlib.Tactic.Linarith

/-! Compatibility of two paths with an identical flat contribution.
Both cutoffs and the distance from the joint to the interior edge
can be chosen after the desired absolute precision. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Fillet

open Set MeasureTheory Filter TwoSided

def Expense (S : Finset Site → ℝ) (R d e : ℝ) (A B : Set ℂ) (X : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop, ∃ N : ℝ, ∀ l q H : ℝ,
    max N T < l → max N T < q → max N T < H →
    ∀ D, e ≤ D → D < H → toll S l q H T R D ≤ ε →
      |adjusted S l q H T e B - adjusted S l q H T d A - X| < 2*ε

def work (S : Finset Site → ℝ) (f V : ℝ → ℝ → ℝ) (a b : ℝ) :=
  ∫ t in Ioc a b, ∫ x in Iio 0, flux S f V t x

variable {S : Finset Site → ℝ} {M : ℝ} {f V : ℝ → ℝ → ℝ} {a b R d e : ℝ}
    {A B C : Set ℂ} {X Y Z : ℝ}

theorem Plateau.expense (h : Plateau f a b R d e)
    (hs : Submodular S) (ht : TranslationInvariant S) (hm : SiteBound S M)
    (he : ExteriorDecay S) (hR : 0 < R)
    (hv : Measurable (Function.uncurry V))
    (hd : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun u => f u x) (V t x) t)
    (hn : ∃ L, ∀ t ∈ Ioo a b, ∀ x, V t x ∈ Icc 0 L)
    (hi : Integrable (Function.uncurry (flux S f V))
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Iio 0)))) :
    Expense S R d e (under f a) (under f b) (work S f V a b) := by
  intro ε hε
  filter_upwards [h.core_limit hs hm hv hd hn hi hε,eventually_ge_atTop R] with T hp hT
  obtain ⟨N,hN⟩ := hp
  refine ⟨N,fun l q H hl hq hH D hD hH' hu => ?_⟩
  obtain ⟨hl₁,hl₂⟩ := max_lt_iff.mp hl
  obtain ⟨hq₁,hq₂⟩ := max_lt_iff.mp hq
  have hv' := h.adjusted_bound hs ht hm he hR hT hl₂.le ((hR.trans_le hT).trans hq₂) hD hH'
  obtain ⟨hp₁,hp₂⟩ := abs_lt.mp (hN l q H hl₁ hq₁ (max_lt_iff.mp hH).1)
  unfold work
  exact abs_lt.mpr ⟨by linarith only [hε,hp₁,hv'.1],by linarith only [hp₂,hu,hv'.2]⟩

theorem work_concat (h₁ : Expense S R 0 d A B X) (h₂ : Expense S R d e B C Y)
    (h₃ : Expense S R 0 e A C Z) (hd : d ≤ e)
    (hq : ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop, ∀ N : ℝ, ∃ l q H : ℝ,
      max N T < l ∧ max N T < q ∧ max N T < H ∧ e < H ∧ toll S l q H T R e ≤ ε) :
    Z = X + Y := by
  by_contra hne
  let ε := |Z - (X + Y)| / 6
  have hp : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  obtain ⟨T,⟨m,hm⟩,⟨n,hn⟩,⟨r,hr⟩,hT⟩ :=
    ((h₁ ε hp).and ((h₂ ε hp).and ((h₃ ε hp).and (hq ε hp)))).exists
  let k := max m (max n r)
  obtain ⟨l,q,H,hl,hq',hH,he,hu⟩ := hT k
  have lowers {x : ℝ} (hx : x ≤ k) :=
    And.intro (lt_of_le_of_lt (max_le_max hx (le_refl T)) hl)
      (And.intro (lt_of_le_of_lt (max_le_max hx (le_refl T)) hq')
        (lt_of_le_of_lt (max_le_max hx (le_refl T)) hH))
  obtain ⟨hm₁,hm₂,hm₃⟩ := lowers (le_max_left m (max n r))
  obtain ⟨hn₁,hn₂,hn₃⟩ := lowers ((le_max_left n r).trans (le_max_right m (max n r)))
  obtain ⟨hr₁,hr₂,hr₃⟩ := lowers ((le_max_right n r).trans (le_max_right m (max n r)))
  obtain ⟨ha,hb⟩ := abs_lt.mp (hm _ _ _ hm₁ hm₂ hm₃ e hd he hu)
  obtain ⟨hc,hd'⟩ := abs_lt.mp (hn _ _ _ hn₁ hn₂ hn₃ e le_rfl he hu)
  obtain ⟨hf,hg⟩ := abs_lt.mp (hr _ _ _ hr₁ hr₂ hr₃ e le_rfl he hu)
  have hh : |Z - (X + Y)| < 6*ε :=
    abs_lt.mpr ⟨by linarith only [ha,hc,hg],by linarith only [hb,hd',hf]⟩
  unfold ε at hh
  linarith only [hh]

end UniqueCFT.Entropy.Sweep.Shoulder.Fillet
end
