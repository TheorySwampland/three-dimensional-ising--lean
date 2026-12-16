module

public import UniqueCFT.Lattice.Loop.Endpoint
public import UniqueCFT.Lattice.Loop.WingLimit

/-! Local changes of conditioning regions and the collar are separated
from the one-radius bounds. The latter are supplied at every endpoint
by the same sector estimate and polygon estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.AngularProbe

open Filter Set MeasureTheory Real QFTModel.Ising3D Entropy Entropy.Sweep Loop FiniteArm

variable {ν : CriticalState} {P : AngularProfile} {Ω : Type*} [MeasurableSpace Ω]

structure ShapeBudget (Q : AngularProbe P Ω) (h : LoopData P (planeEntropy ν) (log 2))
    (t : ℕ → ℝ) : Prop where
  upper : PolynomialBudget P (Q.law t) (Q.upperPrice (planeEntropy ν) t)
  repair : ∃ K : ℝ, 1 ≤ K ∧ ∀ d ∈ ({K, 2*K} : Set ℝ), ∀ a : RepairAperture P,
    a.angle =ᶠ[atTop] (fun i => d * P.scale i) →
    PolynomialBudget P (Q.law t) (Q.repairPrice h a t)
  collar : Q.CollarBound h t

/-- Two estimates common to every sequence at the same aperture schedule. -/
structure ArmBudget (ν : CriticalState) (P : AngularProfile) (C : ℝ) : Prop where
  sector : ∃ c D K A : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 ≤ D ∧ 0 ≤ K ∧ 0 ≤ A ∧
    FarArmBound ν P.α P.η c D K A
  polygon : ∃ δ L : ℝ, 0 < δ ∧ 0 ≤ L ∧ PolygonLoss ν P.α P.p C P.η δ L

variable {Q : AngularProbe P Ω} {h : LoopData P (planeEntropy ν) (log 2)}
    {C : ℝ} {t : ℕ → ℝ}

theorem ShapeBudget.of_wing (hg : Q.ShapeBudget h t) (hl : Q.localRadii)
    (hs : Q.innerSupport) (hw : Q.WingLimit (planeEntropy ν) t) :
    Q.PlaneBudget h t := by
  obtain ⟨hp,hn,hx⟩ := hw.all h hl hs
  exact ⟨hp,hn,hx,hg.upper,hg.repair,hg.collar⟩

theorem ShapeBudget.of_retained (hg : Q.ShapeBudget h t) (hl : Q.localRadii)
    (hs : Q.innerSupport) (ha : ArmBudget ν P C) (hr : RetainedLimit ν P C t) :
    Q.PlaneBudget h t := by
  obtain ⟨c,D,K,A,hc,hc',hD,hK,hA,hf⟩ := ha.sector
  obtain ⟨δ,L,hd,hL,hp⟩ := ha.polygon
  exact hg.of_wing hl hs (hr.wing Q hf hc hc' hD hK hA hp hd hL)

end UniqueCFT.Selection.AngularProbe
end
