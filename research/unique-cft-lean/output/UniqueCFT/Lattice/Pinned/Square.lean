module

public import UniqueCFT.Entropy.Pinned.Rectangle
public import UniqueCFT.Lattice.PlanePinBridge

/-! From product domination in actual pinned Gibbs boxes to the
information cost of a buffered rectangle.

The pointwise hypothesis fixes the geometry first. It includes arbitrary
pins, arbitrary unmeasured targets, and the entire unmeasured exterior. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Partition

/-- Product domination at one geometric rectangle in one finite box.
The target sets and the prior record may depend on the box. -/
def planeRectangleAt (n : ℕ) (pos : PlaneSite → ℂ) (C x y l t d : ℝ) : Prop :=
  ∀ {Z P Q : Finset PlaneSite} (hz : Z ⊆ planeBox n),
    P ⊆ planeBox n \ Z → Q ⊆ planeBox n \ Z → ∀ hd : Disjoint P Q,
      (∀ i ∈ P, InRectangle x y l t (pos i)) →
      (∀ i ∈ Q, Outside x y l t d (pos i)) → ∀ p : Pattern Z,
        Mutual.ProductBound (Mutual.finiteJoint (planePinnedLaw hz p) (planeBox n \ Z) hd)
          (Real.exp (C * (1 + max l t / d)))

/-- Uniform product hypothesis for a fixed finite box and frame. -/
def planeRectangleProductBound (n : ℕ) (pos : PlaneSite → ℂ) (C d₀ : ℝ) : Prop :=
  ∀ x y l t d : ℝ, 0 ≤ l → 0 ≤ t → 0 < max l t → 0 < d → d₀ ≤ d →
    planeRectangleAt n pos C x y l t d

/-- Square version used in the finite partition argument. -/
def planeSquareProductBound (n : ℕ) (pos : PlaneSite → ℂ) (C d₀ : ℝ) : Prop :=
  ∀ x y l d : ℝ, 0 < l → 0 < d → d₀ ≤ d → planeRectangleAt n pos C x y l l d

variable {n : ℕ} {pos : PlaneSite → ℂ} {C d₀ x y l t d : ℝ}
  {Z P Q K : Finset PlaneSite}

theorem planeRectangleAt.pinned (h : planeRectangleAt n pos C x y l t d)
    (hz : Z ⊆ planeBox n) (hp : P ⊆ planeBox n \ Z) (hq : Q ⊆ planeBox n \ Z)
    (hd : Disjoint P Q) (hP : ∀ i ∈ P, InRectangle x y l t (pos i))
    (hQ : ∀ i ∈ Q, Outside x y l t d (pos i)) (p : Pattern Z) :
    cmi (finiteEntropy (planePinnedLaw hz p) (planeBox n \ Z)) P ∅ Q ≤
      C * (1 + max l t / d) := by
  have hh := Mutual.cmi_finiteEntropy_le_log _ _ hd (Finset.union_subset hp hq)
    (h hz hp hq hd hP hQ p)
  rwa [Real.log_exp] at hh

theorem planeRectangleAt.pinned_exterior (h : planeRectangleAt n pos C x y l t d)
    (hz : Z ⊆ planeBox n) (hp : P ⊆ planeBox n \ Z) (hk : P ⊆ K)
    (hP : ∀ i ∈ P, InRectangle x y l t (pos i))
    (hQ : ∀ i ∈ (planeBox n \ Z) \ K, Outside x y l t d (pos i)) (p : Pattern Z) :
    cmi (finiteEntropy (planePinnedLaw hz p) (planeBox n \ Z)) P ∅ ((planeBox n \ Z) \ K) ≤
      C * (1 + max l t / d) :=
  h.pinned hz hp Finset.sdiff_subset (disjoint_sdiff_self_right.mono_left hk) hP hQ p

theorem planeRectangleAt.average (h : planeRectangleAt n pos C x y l t d)
    (hz : Z ⊆ planeBox n) (hp : P ⊆ planeBox n \ Z) (hq : Q ⊆ planeBox n \ Z)
    (hd : Disjoint P Q) (hP : ∀ i ∈ P, InRectangle x y l t (pos i))
    (hQ : ∀ i ∈ Q, Outside x y l t d (pos i)) :
    info (Pinned.profile (planeBoxLaw n) (planeBox n)) Z P Q ≤ C * (1 + max l t / d) := by
  apply Pinned.info_le_of_branches _ hp hq
  intro p _
  rw [← planePinnedLaw_eq hz p]
  exact h.pinned hz hp hq hd hP hQ p

theorem planeRectangleAt.unpinned (h : planeRectangleAt n pos C x y l t d)
    (hp : P ⊆ planeBox n) (hq : Q ⊆ planeBox n) (hd : Disjoint P Q)
    (hP : ∀ i ∈ P, InRectangle x y l t (pos i))
    (hQ : ∀ i ∈ Q, Outside x y l t d (pos i)) :
    cmi (finiteEntropy (planeBoxLaw n) (planeBox n)) P ∅ Q ≤ C * (1 + max l t / d) := by
  rw [← Pinned.info_unpinned _ hp hq]
  exact h.average (Finset.empty_subset _) (by simpa using hp) (by simpa using hq) hd hP hQ

theorem planeRectangleProductBound.square (h : planeRectangleProductBound n pos C d₀) :
    planeSquareProductBound n pos C d₀ :=
  fun x y l d hl hd hd₀ => h x y l l d hl.le hl.le (hl.trans_le (le_max_left _ _)) hd hd₀

theorem planeRectangleBound_of_product (h : planeRectangleProductBound n pos C d₀) :
    RectangleBound (planeBox n) (Pinned.profile (planeBoxLaw n) (planeBox n)) pos C d₀ := by
  intro Z P Q hz hp hq hd x y l t d hl ht hm he hd₀ hP hQ
  exact planeRectangleAt.average (h x y l t d hl ht hm he hd₀) hz hp hq hd hP hQ

theorem planeSquareBound_of_product (h : planeSquareProductBound n pos C d₀) :
    SquareBound (planeBox n) (Pinned.profile (planeBoxLaw n) (planeBox n)) pos C d₀ := by
  intro Z P Q hz hp hq hd x y l d hl he hd₀ hP hQ
  simpa only [max_self] using planeRectangleAt.average (h x y l d hl he hd₀) hz hp hq hd hP hQ

end UniqueCFT
end
