module

public import UniqueCFT.Entropy.Loop.ForceSample
public import UniqueCFT.Entropy.Loop.Growth

/-! The physical two-wing horizontal force. Equality of the left and
right readings at mixed angles proves order on the equal-angle diagonal.
An upper bound is only needed at one fixed opening. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder

open Set MeasureTheory Real Filter

/-- Integrated horizontal pressure from the left shoulder. -/
def mixed (S : Finset Site → ℝ) (R β r γ : ℝ) : ℝ :=
  ∫ y in Ioi (0 : ℝ), fromLeft S R β r γ y

def force (S : Finset Site → ℝ) (R r β : ℝ) : ℝ := mixed S R β r β

/-- The left and right readings agree. Integrability on the far shoulder
is only requested at the single largest opening. -/
structure Balance (S : Finset Site → ℝ) (η : ℝ) : Prop where
  positive : 0 < η
  angle : η < π
  left : ∀ R r, 0 < R → 0 < r → ∀ β ∈ Ioc 0 η,
    IntegrableOn (fromLeft S R β r η) (Ioi 0)
  right : ∀ R r, 0 < R → 0 < r → ∀ γ ∈ Ioc 0 η,
    IntegrableOn (fromRight S R η r γ) (Ioi 0)
  same : ∀ R r, 0 < R → 0 < r → ∀ β ∈ Ioc 0 η, ∀ γ ∈ Icc β η,
    mixed S R β r γ = ∫ y in Ioi (0 : ℝ), fromRight S R β r γ y

theorem measurable_force (S : Finset Site → ℝ) :
    Measurable (fun z : (ℝ × ℝ) × ℝ => force S z.1.1 z.1.2 z.2) := by
  have hm : Measurable (fun p : ((ℝ × ℝ) × ℝ) × ℝ =>
      fromLeft S p.1.1.1 p.1.2 p.1.1.2 p.1.2 p.2) :=
    measurable_fromLeft S measurable_fst.fst.fst measurable_fst.snd
      measurable_fst.fst.snd measurable_fst.snd measurable_snd
  exact hm.stronglyMeasurable.integral_prod_right.measurable

variable {S : Finset Site → ℝ} {M R r β γ η C : ℝ}

theorem nonneg (hs : Submodular S) (hb : SiteBound S M) (R r β : ℝ) :
    0 ≤ force S R r β := integral_nonneg (fromLeft_nonneg hs hb _ _ _ _)

namespace Balance

theorem integrable_left (h : Balance S η) (hs : Submodular S) (hb : SiteBound S M)
    (hR : 0 < R) (hr : 0 < r) (hβ : β ∈ Ioc 0 η) (hγ : γ ∈ Ioc 0 η) :
    IntegrableOn (fromLeft S R β r γ) (Ioi 0) := by
  apply (h.left R r hR hr β hβ).mono' (measurable_fromLeft S measurable_const measurable_const
    measurable_const measurable_const measurable_id').aestronglyMeasurable
  exact Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (fromLeft_nonneg hs hb _ _ _ _ _)]
    exact fromLeft_mono hs hb R β hr hγ.1 hγ.2 h.angle y

theorem integrable_right (h : Balance S η) (hs : Submodular S) (hb : SiteBound S M)
    (hR : 0 < R) (hr : 0 < r) (hβ : β ∈ Ioc 0 η) (hγ : γ ∈ Ioc 0 η) :
    IntegrableOn (fromRight S R β r γ) (Ioi 0) := by
  apply (h.right R r hR hr γ hγ).mono' (measurable_fromRight S measurable_const measurable_const
    measurable_const measurable_const measurable_id').aestronglyMeasurable
  exact Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (fromRight_nonneg hs hb _ _ _ _ _)]
    exact fromRight_mono hs hb R r γ hβ.1 hβ.2 h.angle y

theorem mono (h : Balance S η) (hs : Submodular S) (hb : SiteBound S M)
    (hR : 0 < R) (hr : 0 < r) : MonotoneOn (force S R r) (Ioc 0 η) := by
  intro β hβ γ hγ hβγ
  calc
    force S R r β ≤ mixed S R β r γ :=
      integral_mono (h.integrable_left hs hb hR hr hβ hβ)
        (h.integrable_left hs hb hR hr hβ hγ)
        (fromLeft_mono hs hb R β hr hβ.1 hβγ (hγ.2.trans_lt h.angle))
    _ ≤ force S R r γ := by
      rw [force, h.same R r hR hr β hβ γ ⟨hβγ, hγ.2⟩, h.same R r hR hr γ hγ γ ⟨le_rfl, hγ.2⟩]
      exact integral_mono (h.integrable_right hs hb hR hr hβ hγ)
        (h.integrable_right hs hb hR hr hγ hγ)
        (fromRight_mono hs hb R r γ hβ.1 hβγ (hγ.2.trans_lt h.angle))

theorem control (h : Balance S η) (hs : Submodular S) (hb : SiteBound S M) (hc : 0 ≤ C)
    (hu : ∀ R r, 0 < R → 0 < r →
      (R + r) * force S R r η ≤ C * (1 + log (2 + R + r)) ^ 2) :
    ForceControl (force S) η C := by
  refine ⟨h.positive, hc, measurable_force S, fun _ _ => h.mono hs hb,
    fun R r _ _ β _ => nonneg hs hb R r β, ?_⟩
  intro R r hR hr β hβ
  exact (mul_le_mul_of_nonneg_left (h.mono hs hb hR hr hβ ⟨h.positive, le_rfl⟩ hβ.2)
    (add_pos hR hr).le).trans (hu R r hR hr)

end Balance
end UniqueCFT.Entropy.Sweep.Shoulder
end
