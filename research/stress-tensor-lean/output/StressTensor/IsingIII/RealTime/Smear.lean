module

public import StressTensor.IsingIII.RealTime.Point
public import StressTensor.IsingIII.RealTime.Oscillation.Operator.Main
public import StressTensor.IsingIII.RealTime.Schur.Adjoint

/-! Schwartz smearing of point matrices on the physical magnetic
representation. Time integration gives arbitrary decay in the difference
of the two energies. The resulting action preserves every smooth vector
and only three graph powers are spent, at every order. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero join_succ foot foot_join join_foot)
open scoped InnerProductSpace ComplexConjugate SchwartzMap

variable {R : WightmanFamily 2}

abbrev domain (R : WightmanFamily 2) := Schur.smoothDomain (evolution R)

theorem domain_dense (R : WightmanFamily 2) : Dense (domain R : Set (GNS.space R)) :=
  Schur.dense_smoothDomain (spectrum R)

/-- The spatially dependent matrix in the physical unit bands. -/
structure PointMatrix (R : WightmanFamily 2) where
  block : Place → ℕ → ℕ → GNS.space R →L[ℂ] GNS.space R
  cost : ℝ
  nonneg : 0 ≤ cost
  bound : ∀ y m n, ‖block y m n‖ ≤ cost * Schur.growth m n
  continuous : ∀ m n ξ, Continuous (fun y => block y m n ξ)
  input : ∀ y m n ξ, block y m n (project R n ξ) = block y m n ξ
  output : ∀ y m n ξ, project R m (block y m n ξ) = block y m n ξ

namespace PointMatrix

variable (P : PointMatrix R) (f : 𝓢(Point 2, ℂ))

def smear (m n : ℕ) : GNS.space R →L[ℂ] GNS.space R :=
  Oscillation.operator (spectrum R) m n (fun y => P.block y m n)
    (P.continuous m n) (fun y => P.bound y m n) f

theorem smear_inner (m n : ℕ) (ξ η : GNS.space R) :
    ⟪ξ, P.smear f m n η⟫_ℂ = ∫ y, ∫ t, f (join t y) *
      ⟪(evolution R).U (-t) (project R m ξ),
        P.block y m n ((evolution R).U (-t) (project R n η))⟫_ℂ :=
  Oscillation.operator_inner (spectrum R) m n _ (P.continuous m n)
    (fun y => P.bound y m n) f ξ η

def size (N : ℕ) := Oscillation.decayCost N * Oscillation.testSize N f * P.cost

theorem controlled : Schur.Controlled (evolution R) (P.smear f) (P.size f) where
  nonneg N := mul_nonneg (mul_nonneg (Oscillation.decayCost_nonneg N)
    (Oscillation.testSize_nonneg N f)) P.nonneg
  output m n ξ := Oscillation.operator_mem (spectrum R) m n _ (P.continuous m n)
    (fun y => P.bound y m n) f ξ
  input m n ξ := Oscillation.operator_input (spectrum R) m n _ (P.continuous m n)
    (fun y => P.bound y m n) f ξ
  bound N m n := by
    refine (Oscillation.operator_norm (spectrum R) m n (fun y => P.block y m n)
      (P.continuous m n) (fun y => P.bound y m n) f N).trans_eq ?_
    rw [size, mul_assoc _ P.cost]

def field (ξ : GNS.space R) : GNS.space R := Schur.reconstruct (P.smear f) ξ

def action : domain R →ₗ[ℂ] domain R := (P.controlled f).act (spectrum R)

def operator : GNS.space R →ₗ.[ℂ] GNS.space R := (P.controlled f).op (spectrum R)

theorem action_apply (ξ : domain R) : (P.action f ξ).val = P.field f ξ.val := rfl

theorem operator_dense : Dense ((P.operator f).domain : Set (GNS.space R)) :=
  domain_dense R

theorem operator_apply (ξ : (P.operator f).domain) :
    P.operator f ξ = P.field f ξ.val := rfl

theorem field_block (m n : ℕ) (ξ : GNS.space R) :
    project R m (P.field f (project R n ξ)) = P.smear f m n ξ :=
  (P.controlled f).block_eq m n ξ

variable {ξ η : GNS.space R}

theorem smooth (hx : Smooth R ξ) : Smooth R (P.field f ξ) :=
  (P.controlled f).smooth (spectrum R) hx

theorem field_inner (ξ : GNS.space R) (hy : Smooth R η) :
    ⟪ξ, P.field f η⟫_ℂ = ∑' m, ∑' n, ⟪ξ, P.smear f m n η⟫_ℂ :=
  (P.controlled f).inner_right (spectrum R) ξ hy

theorem field_sum (hx : Smooth R ξ) :
    HasSum (fun m => ∑' n, P.smear f m n ξ) (P.field f ξ) :=
  (P.controlled f).hasSum (spectrum R) hx

theorem field_add (hx : Smooth R ξ) (hy : Smooth R η) :
    P.field f (ξ+η) = P.field f ξ + P.field f η :=
  (P.controlled f).reconstruct_add (spectrum R) hx hy

theorem field_smul (c : ℂ) (hx : Smooth R ξ) :
    P.field f (c • ξ) = c • P.field f ξ :=
  (P.controlled f).reconstruct_smul (spectrum R) c hx

def constant (m : ℕ) : ℝ :=
  2^m * Schur.cost * Oscillation.decayCost (m+5) * P.cost

theorem constant_nonneg (m : ℕ) : 0 ≤ P.constant m :=
  mul_nonneg (mul_nonneg (mul_nonneg (by positivity) Schur.cost_pos.le)
    (Oscillation.decayCost_nonneg _)) P.nonneg

theorem loss (hx : Smooth R ξ) (m : ℕ) :
    graphNorm m (P.field f ξ) ≤
      P.constant m * Oscillation.testSize (m+5) f * graphNorm (m+3) ξ := by
  refine ((P.controlled f).loss (spectrum R) hx m).trans_eq ?_
  unfold constant size graphNorm
  ring

end PointMatrix

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {Δ : ℝ} {a : ℕ → ℝ} {h : IsMagneticCFTLimit ν z μ R Δ}
    {p : NormalizationTest} {ha : IsVanishingMesh a}

namespace Source

variable (D : Source h p ha) (M : Unit.Model μ R p) (i j : Fin 3)

/-- The matrices come from the family of shell integrals fixed by the
given realization, with the Wick factor on each time index. -/
def matrix : PointMatrix R where
  block y := D.block M y i j
  cost := D.blockCost
  nonneg := D.blockCost_pos.le
  bound y := D.block_bound M y i j
  continuous := D.block_continuous M i j
  input y := D.block_input M y i j
  output y := D.block_output M y i j

abbrev stress := (D.matrix M i j).field

theorem stress_smooth (f : 𝓢(Point 2, ℂ)) {ξ : GNS.space R} (hx : Smooth R ξ) :
    Smooth R (D.stress M i j f ξ) := (D.matrix M i j).smooth f hx

theorem stress_loss (f : 𝓢(Point 2, ℂ)) {ξ : GNS.space R} (hx : Smooth R ξ) (m : ℕ) :
    graphNorm m (D.stress M i j f ξ) ≤ (D.matrix M i j).constant m *
      Oscillation.testSize (m+5) f * graphNorm (m+3) ξ :=
  (D.matrix M i j).loss f hx m

end Source
end StressTensor.IsingIII.RealTime
end
