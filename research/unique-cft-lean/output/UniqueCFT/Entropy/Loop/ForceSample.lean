module

public import UniqueCFT.Entropy.Loop.ForceRegion

/-! Horizontal components of the rooted pressure. A single positive
height coordinate covers both the circular part and the infinite ray. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder

open Set MeasureTheory TwoSided Real

def point (s β y : ℝ) : ℂ := abscissa s β y + (y : ℂ) * Complex.I

/-- The left wing is read with its continuation as the reference region. -/
def fromLeft (S : Finset Site → ℝ) (R β r γ y : ℝ) : ℝ :=
  pressure S (left R β) (-point R β y) - pressure S (joint R β r γ) (-point R β y)

/-- On the right wing the order of the two pressures is reversed. -/
def fromRight (S : Finset Site → ℝ) (R β r γ y : ℝ) : ℝ :=
  pressure S (joint R β r γ) (point r γ y) - pressure S (right r γ) (point r γ y)

variable {X : Type*} [MeasurableSpace X] {s ψ t φ y : X → ℝ}

theorem measurable_point (hs : Measurable s) (hψ : Measurable ψ) (hy : Measurable y) :
    Measurable (fun x => point (s x) (ψ x) (y x)) :=
  (Complex.measurable_ofReal.comp (measurable_abscissa hs hψ hy)).add
    ((Complex.measurable_ofReal.comp hy).mul_const _)

theorem measurable_fromLeft (S : Finset Site → ℝ) (hs : Measurable s) (hψ : Measurable ψ)
    (ht : Measurable t) (hφ : Measurable φ) (hy : Measurable y) :
    Measurable (fun x => fromLeft S (s x) (ψ x) (t x) (φ x) (y x)) :=
  (measurable_pressure S (measurable_left hs hψ) (measurable_point hs hψ hy).neg).sub
    (measurable_pressure S (measurable_joint hs hψ ht hφ) (measurable_point hs hψ hy).neg)

theorem measurable_fromRight (S : Finset Site → ℝ) (hs : Measurable s) (hψ : Measurable ψ)
    (ht : Measurable t) (hφ : Measurable φ) (hy : Measurable y) :
    Measurable (fun x => fromRight S (s x) (ψ x) (t x) (φ x) (y x)) :=
  (measurable_pressure S (measurable_joint hs hψ ht hφ) (measurable_point ht hφ hy)).sub
    (measurable_pressure S (measurable_right ht hφ) (measurable_point ht hφ hy))

variable {S : Finset Site → ℝ} {M β γ δ r : ℝ}

theorem fromLeft_nonneg (hs : Submodular S) (hb : SiteBound S M) (R β r γ y : ℝ) :
    0 ≤ fromLeft S R β r γ y :=
  sub_nonneg.mpr (pressure_antitone hs hb (left_measurableSet _ _)
    (joint_measurableSet _ _ _ _) (left_joint _ _ _ _) _)

theorem fromRight_nonneg (hs : Submodular S) (hb : SiteBound S M) (R β r γ y : ℝ) :
    0 ≤ fromRight S R β r γ y :=
  sub_nonneg.mpr (pressure_antitone hs hb (joint_measurableSet _ _ _ _)
    (right_measurableSet _ _) (joint_right _ _ _ _) _)

theorem fromLeft_mono (hs : Submodular S) (hb : SiteBound S M) (R β : ℝ)
    (hr : 0 < r) (hγ : 0 < γ) (hγδ : γ ≤ δ) (hδ : δ < π) (y : ℝ) :
    fromLeft S R β r γ y ≤ fromLeft S R β r δ y :=
  sub_le_sub_left (pressure_antitone hs hb (joint_measurableSet _ _ _ _)
    (joint_measurableSet _ _ _ _) (union_subset_union Subset.rfl (added_mono hr hγ hγδ hδ)) _) _

theorem fromRight_mono (hs : Submodular S) (hb : SiteBound S M) (R r γ : ℝ)
    (hβ : 0 < β) (hβδ : β ≤ δ) (hδ : δ < π) (y : ℝ) :
    fromRight S R β r γ y ≤ fromRight S R δ r γ y :=
  sub_le_sub_right (pressure_antitone hs hb (joint_measurableSet _ _ _ _)
    (joint_measurableSet _ _ _ _) (union_subset_union (left_antitone R hβ hβδ hδ) Subset.rfl) _) _

end UniqueCFT.Entropy.Sweep.Shoulder
end
