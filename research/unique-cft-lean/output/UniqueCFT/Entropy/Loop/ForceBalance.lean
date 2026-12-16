module

public import UniqueCFT.Entropy.Loop.ForceWindow
public import UniqueCFT.Entropy.Loop.ForceFatou

/-! Mixed-angle force balance at finite window size yields an integrable
majorant in the limit by Fatou's lemma. No uniform bound on ray lengths
is used when passing the magnitude estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder

open Set MeasureTheory Filter Real
open scoped Topology

def windowForce (S : Finset Site → ℝ) (n : ℕ) (R β r γ : ℝ) :=
  ∫ y in Ioi (0 : ℝ), windowLeft S n R β r γ y

/-- Only horizontal translation identities, with no growth assumptions. -/
structure Translation (S : Finset Site → ℝ) (η : ℝ) : Prop where
  positive : 0 < η
  small : η ≤ π / 2
  finite : ∀ n R r, 0 < R → 0 < r → ∀ β ∈ Ioc 0 η, ∀ γ ∈ Ioc 0 η,
    windowForce S n R β r γ = ∫ y in Ioi (0 : ℝ), windowRight S n R β r γ y
  limit : ∀ R r, 0 < R → 0 < r → ∀ β ∈ Ioc 0 η, ∀ γ ∈ Icc β η,
    mixed S R β r γ = ∫ y in Ioi (0 : ℝ), fromRight S R β r γ y

variable {S : Finset Site → ℝ} {M R r β γ η : ℝ}

namespace Translation

theorem angle (h : Translation S η) : η < π :=
  h.small.trans_lt (half_lt_self pi_pos)

theorem fixed_le (h : Translation S η) (hs : Submodular S) (hb : SiteBound S M)
    (n : ℕ) (hR : 0 < R) (hr : 0 < r) (hβ : β ∈ Ioc 0 η) (hγ : γ ∈ Ioc 0 η) :
    windowForce S n R β r γ ≤ windowForce S n R η r η := by
  have he : η ∈ Ioc 0 η := ⟨h.positive, le_rfl⟩
  calc
    windowForce S n R β r γ ≤ windowForce S n R β r η := by
      apply integral_mono (integrable_windowLeft hb _ _ _ _ _) (integrable_windowLeft hb _ _ _ _ _)
      intro y
      exact sub_le_sub_left (TwoSided.sample_antitone hs hb n (joint_measurableSet _ _ _ _)
        (joint_measurableSet _ _ _ _) (union_subset_union Subset.rfl
          (added_mono hr hγ.1 hγ.2 h.angle)) _) _
    _ ≤ windowForce S n R η r η := by
      rw [h.finite n R r hR hr β hβ η he, h.finite n R r hR hr η he η he]
      apply integral_mono (integrable_windowRight hb _ _ _ _ _) (integrable_windowRight hb _ _ _ _ _)
      intro y
      exact sub_le_sub_right (TwoSided.sample_antitone hs hb n (joint_measurableSet _ _ _ _)
        (joint_measurableSet _ _ _ _) (union_subset_union
          (left_antitone R hβ.1 hβ.2 h.angle) Subset.rfl) _) _

theorem balance (h : Translation S η) (hs : Submodular S) (hb : SiteBound S M)
    (hu : ∀ R r, 0 < R → 0 < r → ∃ c : ℕ → ℝ, ∃ C,
      Tendsto c atTop (𝓝 C) ∧ ∀ n, windowForce S n R η r η ≤ c n) :
    Balance S η := by
  have he : η ∈ Ioc 0 η := ⟨h.positive, le_rfl⟩
  refine ⟨h.positive, h.angle, ?_, ?_, h.limit⟩
  · intro R r hR hr β hβ
    obtain ⟨c,C,hc,hu'⟩ := hu R r hR hr
    exact (integral_limit (μ := volume.restrict (Ioi (0 : ℝ)))
      (fun n => integrable_windowLeft hb n R β r η)
      (fun n => windowLeft_nonneg hs hb n R β r η)
      (tendsto_windowLeft hs hb R β r η)
      (Eventually.of_forall fun n => (h.fixed_le hs hb n hR hr hβ he).trans (hu' n)) hc).1
  · intro R r hR hr γ hγ
    obtain ⟨c,C,hc,hu'⟩ := hu R r hR hr
    exact (integral_limit (μ := volume.restrict (Ioi (0 : ℝ)))
      (fun n => integrable_windowRight hb n R η r γ)
      (fun n => windowRight_nonneg hs hb n R η r γ)
      (tendsto_windowRight hs hb R η r γ)
      (Eventually.of_forall fun n => (h.finite n R r hR hr η he γ hγ).symm.trans_le
        ((h.fixed_le hs hb n hR hr he hγ).trans (hu' n))) hc).1

end Translation
end UniqueCFT.Entropy.Sweep.Shoulder
end
