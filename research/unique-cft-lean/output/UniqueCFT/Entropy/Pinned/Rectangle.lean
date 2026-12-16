module

public import UniqueCFT.Entropy.Pinned.Bound

/-! Buffered rectangular estimates in a common observation frame.
The outside set may be the whole remaining volume beyond the buffer,
after removing an arbitrary record. -/

@[expose] public section
namespace UniqueCFT.Entropy.Partition

variable {ι : Type*} [DecidableEq ι] {U Z P Q K : Finset ι}
  {S : Finset ι → Finset ι → ℝ} {pos : ι → ℂ} {C d₀ : ℝ}

/-- Closed coordinate rectangle with lower corner `(x,y)` and side lengths `l,t`. -/
def InRectangle (x y l t : ℝ) (z : ℂ) : Prop :=
  x ≤ z.re ∧ z.re ≤ x + l ∧ y ≤ z.im ∧ z.im ≤ y + t

/-- Outside the open expansion of the rectangle by `d` in the maximum norm. -/
def Outside (x y l t d : ℝ) (z : ℂ) : Prop :=
  z.re ≤ x - d ∨ x + l + d ≤ z.re ∨ z.im ≤ y - d ∨ y + t + d ≤ z.im

/-- The estimate charges the longer side and applies to every prior record. -/
def RectangleBound (U : Finset ι) (S : Finset ι → Finset ι → ℝ)
    (pos : ι → ℂ) (C d₀ : ℝ) : Prop :=
  ∀ {Z P Q : Finset ι}, Z ⊆ U → P ⊆ U \ Z → Q ⊆ U \ Z → Disjoint P Q →
    ∀ x y l t d : ℝ, 0 ≤ l → 0 ≤ t → 0 < max l t → 0 < d → d₀ ≤ d →
      (∀ i ∈ P, InRectangle x y l t (pos i)) →
      (∀ i ∈ Q, Outside x y l t d (pos i)) →
      info S Z P Q ≤ C * (1 + max l t / d)

theorem RectangleBound.square (h : RectangleBound U S pos C d₀) : SquareBound U S pos C d₀ := by
  intro Z P Q hz hp hq hd x y l d hl he hd₀ hP hQ
  simpa only [max_self] using h hz hp hq hd x y l l d hl.le hl.le (hl.trans_le (le_max_left _ _))
    he hd₀ hP hQ

theorem RectangleBound.exterior (h : RectangleBound U S pos C d₀) (hz : Z ⊆ U)
    (hp : P ⊆ U \ Z) (hk : P ⊆ K)
    (x y l t d : ℝ) (hl : 0 ≤ l) (ht : 0 ≤ t) (hm : 0 < max l t) (hd : 0 < d) (hd₀ : d₀ ≤ d)
    (hP : ∀ i ∈ P, InRectangle x y l t (pos i))
    (hQ : ∀ i ∈ (U \ Z) \ K, Outside x y l t d (pos i)) :
    info S Z P ((U \ Z) \ K) ≤ C * (1 + max l t / d) :=
  h hz hp Finset.sdiff_subset (disjoint_sdiff_self_right.mono_left hk)
    x y l t d hl ht hm hd hd₀ hP hQ

end UniqueCFT.Entropy.Partition
noncomputable section
namespace UniqueCFT.Entropy.Pinned

open Matrix
open MeasureTheory Mutual Partition

variable {ι : Type*} [DecidableEq ι] (ν : ProbabilityMeasure (ι → Bool))
  {U : Finset ι} {C d₀ : ℝ}

/-- The reference factors may depend on the rectangle, the target sets,
and the complete value of the prior record. -/
theorem rectangleBound_of_product {pos : ι → ℂ}
    (h : ∀ {Z P Q : Finset ι}, Z ⊆ U → P ⊆ U \ Z → Q ⊆ U \ Z → ∀ hd : Disjoint P Q,
      ∀ x y l t d : ℝ, 0 ≤ l → 0 ≤ t → 0 < max l t → 0 < d → d₀ ≤ d →
        (∀ i ∈ P, InRectangle x y l t (pos i)) →
        (∀ i ∈ Q, Outside x y l t d (pos i)) →
        ∀ p : Pattern Z, 0 < weight ν p →
          ProductBound (finiteJoint (PinnedLaw ν p) (U \ Z) hd)
            (Real.exp (C * (1 + max l t / d)))) :
    RectangleBound U (profile ν U) pos C d₀ := by
  intro Z P Q hz hp hq hd x y l t d hl ht hm hd' hd₀ hP hQ
  have hh := Pinned.info_le_log ν hp hq hd (h hz hp hq hd x y l t d hl ht hm hd' hd₀ hP hQ)
  rwa [Real.log_exp] at hh

end UniqueCFT.Entropy.Pinned
end
