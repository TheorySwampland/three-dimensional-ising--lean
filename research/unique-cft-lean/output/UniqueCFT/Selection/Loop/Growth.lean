module

public import UniqueCFT.Selection.Loop.Profile
public import UniqueCFT.Selection.Loop.Tail

/-! A common polynomial envelope for the negative-time tail and for
the weighted work. Only the upper anchor at nonnegative time will be
needed for the loop comparison. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open Geometry MeasureTheory Filter Set Real Entropy Entropy.Sweep

variable {P : AngularProfile} {χ : ℝ × ℝ → ℝ} {B β : ℝ} {X : Type*}
    {q : ℝ → (ℝ × ℝ) → SingleWing X}

/-- Time growth already available from the raw angular profile. -/
def growth (P : AngularProfile) (t : ℝ) : ℝ := P.C * (1 + |t|) ^ P.degree

theorem growth_weighted (P : AngularProfile) : Weighted P.α (growth P) 0 := by
  have h := (weightedKernel_integrable P.kernel P.degree).const_mul P.C
  unfold Weighted growth
  simp_rw [zero_add, mul_left_comm (timeKernel P.α _) P.C]
  exact h

theorem Linked.measurable (h : Linked P χ q β) (hc : LabelTest χ P.a P.b B)
    (hn : ∀ᵐ z ∂labelSquare P.a P.b, 0 ≤ χ z) :
    Measurable (rawPotential (labelLaw P.a P.b χ) q) := by
  have := hc.probability hn
  have hm : Measurable (fun z : ℝ × (ℝ × ℝ) => P.U (z.1 + z.2.1, z.1 + z.2.2) β) :=
    P.bounds.measurable.comp (show Measurable
      (fun z : ℝ × (ℝ × ℝ) => ((z.1 + z.2.1, z.1 + z.2.2), β)) by fun_prop)
  rw [funext h.raw]
  exact hm.stronglyMeasurable.integral_prod_right.measurable

theorem Linked.bound (h : Linked P χ q β) (hβ : β ∈ Ioc 0 P.η)
    (hc : LabelTest χ P.a P.b B) :
    ∀ᵐ t, ∀ᵐ z ∂labelLaw P.a P.b χ, |(q t z).potential| ≤ growth P t := by
  have := labelSquare.probability hc.width
  have ht := (P.bounds.fixed hβ).bound
  unfold radiusLaw observationLaw at ht
  have hw := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae ht)
  filter_upwards [hw] with t hu
  have hm : labelLaw P.a P.b χ ≪ labelSquare P.a P.b := withDensity_absolutelyContinuous _ _
  filter_upwards [hm.ae_le hu, h t] with z hz he
  rw [he]
  exact hz

theorem Linked.upper (h : Linked P χ q β) (hβ : β ∈ Ioc 0 P.η)
    (hc : LabelTest χ P.a P.b B) (hn : ∀ᵐ z ∂labelSquare P.a P.b, 0 ≤ χ z) :
    ∀ᵐ t, rawPotential (labelLaw P.a P.b χ) q t ≤ growth P t := by
  have := hc.probability hn
  filter_upwards [h.bound hβ hc] with t ht
  have he := norm_integral_le_of_norm_le
    (f := fun z => (q t z).potential) (μ := labelLaw P.a P.b χ)
    (integrable_const (growth P t)) (by simpa only [Real.norm_eq_abs] using ht)
  rw [integral_const, probReal_univ, one_smul, Real.norm_eq_abs] at he
  exact (le_abs_self _).trans he

/-- It suffices to match the tested loop to the physical disks and
supply the graph-change cost at scales N ≥ 1. -/
structure AnchoredProfile (P : AngularProfile) (χ : ℝ × ℝ → ℝ)
    (q : ℝ → (ℝ × ℝ) → SingleWing X) (S : Finset Site → ℝ)
    (β a c E D J L : ℝ) : Prop where
  linked : Linked P χ q β
  angle : ∀ᵐ t, ∀ᵐ z ∂labelLaw P.a P.b χ, (q t z).side.β = β
  aligned : ∀ᵐ t, ∀ᵐ z ∂labelLaw P.a P.b χ, (q t z).Aligned S t c
  anchored : ∀ t, 0 ≤ t → SingleWing.Anchor (labelLaw P.a P.b χ) (q t) S a c t E D J L
  work : Measurable (rawWork (labelLaw P.a P.b χ) q)

end UniqueCFT.Selection.Loop
end
