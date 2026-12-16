module

public import UniqueCFT.Entropy.Loop.ForceGraph
public import UniqueCFT.Entropy.Loop.ForcePressure

/-! Regions of two shoulders with independently adjustable angles.
Changing one shoulder preserves the other boundary pointwise. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder

open Set Real MeasureTheory

/-- Left convex shoulder continued by the horizontal half-line. -/
def left (R β : ℝ) : Set ℂ :=
  {w | w.im < 0 ∧ -abscissa R β (-w.im) < w.re}

/-- Portion above the horizontal axis added by the right shoulder. -/
def added (r γ : ℝ) : Set ℂ :=
  {w | 0 ≤ w.im ∧ abscissa r γ w.im < w.re}

/-- Right concave shoulder continued by the horizontal half-line. -/
def right (r γ : ℝ) : Set ℂ := {w | w.im < 0} ∪ added r γ

def joint (R β r γ : ℝ) : Set ℂ := left R β ∪ added r γ

theorem left_joint (R β r γ : ℝ) : left R β ⊆ joint R β r γ := subset_union_left

theorem joint_right (R β r γ : ℝ) : joint R β r γ ⊆ right r γ :=
  union_subset_union (fun _ hw => hw.1) Subset.rfl

variable {R r β γ δ : ℝ}

theorem left_antitone (R : ℝ) (hβ : 0 < β) (hβδ : β ≤ δ) (hδ : δ < π) :
    left R δ ⊆ left R β := by
  intro w hw
  exact ⟨hw.1, lt_of_le_of_lt (neg_le_neg
    (abscissa_antitone R hβ hβδ hδ (neg_pos.mpr hw.1))) hw.2⟩

theorem added_mono (hr : 0 < r) (hγ : 0 < γ) (hγδ : γ ≤ δ) (hδ : δ < π) :
    added r γ ⊆ added r δ := by
  intro w hw
  refine ⟨hw.1, lt_of_le_of_lt ?_ hw.2⟩
  rcases hw.1.eq_or_lt with h | h
  · have hz (θ : ℝ) : abscissa r θ 0 = 0 := by
      unfold abscissa reach
      rw [ite_eq_left (by rw [sub_zero]; positivity : 0 ≤ (2 * r - 0) * tan (θ / 2) ^ 2)]
      simp
    rw [← h, hz, hz]
  · exact abscissa_antitone r hγ hγδ hδ h

variable {X : Type*} [MeasurableSpace X] {s ψ t φ : X → ℝ}

theorem measurable_left (hs : Measurable s) (hψ : Measurable ψ) :
    MeasurableSet {p : X × ℂ | p.2 ∈ left (s p.1) (ψ p.1)} := by
  have hi : Measurable (fun p : X × ℂ => p.2.im) := Complex.measurable_im.comp measurable_snd
  have hx : Measurable (fun p : X × ℂ => p.2.re) := Complex.measurable_re.comp measurable_snd
  exact (measurableSet_lt hi measurable_const).inter
    (measurableSet_lt (measurable_abscissa (hs.comp measurable_fst)
      (hψ.comp measurable_fst) hi.neg).neg hx)

theorem measurable_added (hs : Measurable s) (hψ : Measurable ψ) :
    MeasurableSet {p : X × ℂ | p.2 ∈ added (s p.1) (ψ p.1)} := by
  have hi : Measurable (fun p : X × ℂ => p.2.im) := Complex.measurable_im.comp measurable_snd
  have hx : Measurable (fun p : X × ℂ => p.2.re) := Complex.measurable_re.comp measurable_snd
  exact (measurableSet_le measurable_const hi).inter
    (measurableSet_lt (measurable_abscissa (hs.comp measurable_fst)
      (hψ.comp measurable_fst) hi) hx)

theorem measurable_right (hs : Measurable s) (hψ : Measurable ψ) :
    MeasurableSet {p : X × ℂ | p.2 ∈ right (s p.1) (ψ p.1)} :=
  (measurableSet_lt (Complex.measurable_im.comp measurable_snd)
    measurable_const).union (measurable_added hs hψ)

theorem measurable_joint (hs : Measurable s) (hψ : Measurable ψ)
    (ht : Measurable t) (hφ : Measurable φ) :
    MeasurableSet {p : X × ℂ | p.2 ∈ joint (s p.1) (ψ p.1) (t p.1) (φ p.1)} :=
  (measurable_left hs hψ).union (measurable_added ht hφ)

theorem left_measurableSet (R β : ℝ) : MeasurableSet (left R β) :=
  (measurable_id'.prodMk measurable_id') (measurable_left
    (s := fun _ : ℂ => R) (ψ := fun _ => β) measurable_const measurable_const)

theorem right_measurableSet (r γ : ℝ) : MeasurableSet (right r γ) :=
  (measurable_id'.prodMk measurable_id') (measurable_right
    (s := fun _ : ℂ => r) (ψ := fun _ => γ) measurable_const measurable_const)

theorem joint_measurableSet (R β r γ : ℝ) : MeasurableSet (joint R β r γ) :=
  (measurable_id'.prodMk measurable_id') (measurable_joint
    (s := fun _ : ℂ => R) (ψ := fun _ => β) (t := fun _ => r) (φ := fun _ => γ)
    measurable_const measurable_const measurable_const measurable_const)

end UniqueCFT.Entropy.Sweep.Shoulder
end
