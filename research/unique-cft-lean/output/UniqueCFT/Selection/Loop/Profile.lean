module

public import UniqueCFT.Selection.Loop.Physical
public import UniqueCFT.Selection.PotentialFixed

/-! The raw potential at a fixed angle is the tested angular profile.
Its weighted time integrability follows from the growth bound already
used for the moving table. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open Geometry MeasureTheory Filter Set

variable {P : AngularProfile} {χ : ℝ × ℝ → ℝ} {B β : ℝ} {X : Type*}
    {q : ℝ → (ℝ × ℝ) → SingleWing X}

/-- Pointwise in time and almost everywhere in the two label coordinates.
The same physical angle and the same pair are used in both readings. -/
def Linked (P : AngularProfile) (χ : ℝ × ℝ → ℝ) (q : ℝ → (ℝ × ℝ) → SingleWing X) (β : ℝ) : Prop :=
  ∀ t : ℝ, ∀ᵐ z ∂labelLaw P.a P.b χ, (q t z).potential = P.U (t + z.1, t + z.2) β

theorem Linked.raw (h : Linked P χ q β) (t : ℝ) :
    rawPotential (labelLaw P.a P.b χ) q t =
      ∫ z, P.U (t + z.1, t + z.2) β ∂labelLaw P.a P.b χ :=
  integral_congr_ae (h t)

theorem Linked.smooth_eq (h : Linked P χ q β) (t : ℝ) :
    smooth P.α (rawPotential (labelLaw P.a P.b χ) q) t =
      fixedAngle P.α P.a P.b χ P.U t β := by
  rw [fixedAngle, funext h.raw]

theorem Linked.weighted (h : Linked P χ q β) (hβ : β ∈ Ioc 0 P.η)
    (hc : LabelTest χ P.a P.b B) (hn : ∀ᵐ z ∂labelSquare P.a P.b, 0 ≤ χ z) :
    Weighted P.α (rawPotential (labelLaw P.a P.b χ) q) 0 := by
  have := labelSquare.probability hc.width
  have hi := ((P.bounds.fixed hβ).data P.kernel).weighted P.kernel hc 0
  unfold radiusLaw observationLaw at hi
  apply hi.integral_prod_right.congr
  filter_upwards with t
  rw [zero_add, h.raw, labelLaw, integral_withDensity_eq_integral_toReal_smul
    hc.measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hn] with z hz
  simp only [logRadii, ENNReal.toReal_ofReal hz, smul_eq_mul, sub_zero]
  ring

end UniqueCFT.Selection.Loop
end
