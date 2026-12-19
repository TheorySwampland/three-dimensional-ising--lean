module

public import StressTensor.IsingIII.RealTime.Test

/-! The full real tensor test, including all nine entries at once.
Relative support and symmetry constraints on different components
are unnecessary for the energy estimate. -/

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

abbrev Index := Fin 3 × Fin 3
abbrev Window := Index → RealTest

def coordinate (a : Index) : Window →L[ℝ] 𝓢(Point 2, ℂ) :=
  Oscillation.complexify.comp (ContinuousLinearMap.proj a)

/-- A single continuous Schwartz seminorm, independent of the realization. -/
def seminorm (m : ℕ) : Seminorm ℝ Window :=
  ∑ a : Index, (Oscillation.testSize (F := ℂ) (m+5)).comp (coordinate a).toLinearMap

theorem seminorm_apply (m : ℕ) (f : Window) :
    seminorm m f = ∑ a : Index, Oscillation.testSize (m+5) (coordinate a f) := by
  rw [seminorm, sum_apply]
  rfl

theorem seminorm_continuous (m : ℕ) : Continuous (seminorm m) := by
  simp_rw [show (seminorm m : Window → ℝ) = fun f =>
    ∑ a : Index, Oscillation.testSize (m+5) (coordinate a f) from funext (seminorm_apply m)]
  exact continuous_finsetSum _ fun a _ =>
    (Oscillation.continuous_testSize _).comp (coordinate a).continuous

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}

namespace Source

variable (D : Source h p ha) (M : Unit.Model μ R p) (f : Window)

def tensorBlock (m n : ℕ) : GNS.space R →L[ℂ] GNS.space R :=
  ∑ a : Index, (D.matrix M a.1 a.2).smear (coordinate a f) m n

def tensorSize (N : ℕ) :=
  ∑ a : Index, (D.matrix M a.1 a.2).size (coordinate a f) N

theorem tensor_controlled :
    Schur.Controlled (evolution R) (D.tensorBlock M f) (D.tensorSize M f) where
  nonneg N := Finset.sum_nonneg fun a _ =>
    ((D.matrix M a.1 a.2).controlled (coordinate a f)).nonneg N
  output m n ξ := by
    rw [tensorBlock, sum_apply]
    exact Submodule.sum_mem _ fun a _ =>
      ((D.matrix M a.1 a.2).controlled (coordinate a f)).output m n ξ
  input m n ξ := by
    simp only [tensorBlock, sum_apply]
    exact Finset.sum_congr rfl fun a _ =>
      ((D.matrix M a.1 a.2).controlled (coordinate a f)).input m n ξ
  bound N m n := by
    rw [tensorSize, Finset.sum_mul, Finset.sum_div]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
      ((D.matrix M a.1 a.2).controlled (coordinate a f)).bound N m n)

theorem tensor_hermitian (m n : ℕ) (ξ η : GNS.space R) :
    ⟪ξ, D.tensorBlock M f m n η⟫_ℂ = ⟪D.tensorBlock M f n m ξ, η⟫_ℂ := by
  simp only [tensorBlock, sum_apply, inner_sum, sum_inner]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact (D.hermitian M a.1 a.2).smear
    (f := coordinate a f) (g := coordinate a f)
    (fun q => (Complex.conj_ofReal (f a q)).symm) m n ξ η

def tensorField := Schur.reconstruct (D.tensorBlock M f)

def tensorOp := (D.tensor_controlled M f).op (spectrum R)

theorem tensor_smooth {ξ : GNS.space R} (hx : Smooth R ξ) :
    Smooth R (D.tensorField M f ξ) := (D.tensor_controlled M f).smooth (spectrum R) hx

theorem tensor_apply {ξ : GNS.space R} (hx : Smooth R ξ) :
    D.tensorField M f ξ = ∑ a : Index, D.stress M a.1 a.2 (coordinate a f) ξ := by
  refine Band.eq_of_proj (spectrum R) fun m => ?_
  rw [tensorField, (D.tensor_controlled M f).project (spectrum R) hx, map_sum]
  simp only [tensorBlock, sum_apply]
  rw [Summable.tsum_finsetSum (fun a _ =>
    ((D.matrix M a.1 a.2).controlled (coordinate a f)).row_sum m ξ)]
  exact Finset.sum_congr rfl fun a _ =>
    (((D.matrix M a.1 a.2).controlled (coordinate a f)).project (spectrum R) hx m).symm

theorem tensor_size (m : ℕ) :
    D.tensorSize M f (m+5) =
      Oscillation.decayCost (m+5) * D.blockCost * seminorm m f := by
  rw [tensorSize, seminorm_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  change Oscillation.decayCost _ * Oscillation.testSize _ _ * D.blockCost = _
  ring

def tensorCost (m : ℕ) := 2^m * Schur.cost * (Oscillation.decayCost (m+5) * D.blockCost)

theorem tensorCost_nonneg (m : ℕ) : 0 ≤ D.tensorCost m :=
  mul_nonneg (mul_nonneg (by positivity) Schur.cost_pos.le)
    (mul_nonneg (Oscillation.decayCost_nonneg _) D.blockCost_pos.le)

theorem tensor_loss {ξ : GNS.space R} (hx : Smooth R ξ) (m : ℕ) :
    graphNorm m (D.tensorField M f ξ) ≤ D.tensorCost m * seminorm m f * graphNorm (m+3) ξ := by
  refine ((D.tensor_controlled M f).loss (spectrum R) hx m).trans_eq ?_
  rw [D.tensor_size]
  unfold tensorCost graphNorm
  ring

theorem tensor_domain : (D.tensorOp M f).domain = domain R := rfl

theorem tensor_dense : Dense ((D.tensorOp M f).domain : Set (GNS.space R)) :=
  domain_dense R

theorem tensor_symmetric : (D.tensorOp M f).IsFormalAdjoint (D.tensorOp M f) :=
  (D.tensor_controlled M f).op_symmetric (spectrum R) (D.tensor_hermitian M f)

theorem tensor_closable : (D.tensorOp M f).IsClosable :=
  (D.tensor_controlled M f).closable (spectrum R)

theorem tensor_closure :
    (D.tensorOp M f).closure.IsFormalAdjoint (D.tensorOp M f).closure :=
  (D.tensor_controlled M f).closure_symmetric (spectrum R) (D.tensor_hermitian M f)

theorem tensor_core : (D.tensorOp M f).closure.HasCore (domain R) :=
  (D.tensor_controlled M f).core (spectrum R)

/-- A vector-valued tempered distribution on the entire real test space. -/
def tensorTest {ξ : GNS.space R} (hx : Smooth R ξ) : Window →L[ℝ] GNS.space R :=
  ∑ a : Index, (((D.matrix M a.1 a.2).test hx).restrictScalars ℝ).comp (coordinate a)

theorem tensorTest_apply {ξ : GNS.space R} (hx : Smooth R ξ) :
    D.tensorTest M hx f = D.tensorField M f ξ := by
  rw [tensorTest, sum_apply, D.tensor_apply M f hx]
  rfl

end Source
end StressTensor.IsingIII.RealTime
end
