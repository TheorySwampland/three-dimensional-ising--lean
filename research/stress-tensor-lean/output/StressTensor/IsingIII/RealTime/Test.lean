module

public import StressTensor.IsingIII.RealTime.Oscillation.Field.Row
public import StressTensor.IsingIII.RealTime.Schur.Closure

/-! Test dependence of the unbounded point-matrix action. At a fixed
smooth vector it is a vector-valued tempered distribution. For the stress
components conjugating the test gives the formal adjoint on that same
domain. The closure for each real test remains symmetric. -/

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
open scoped Topology

variable {R : WightmanFamily 2}

namespace PointMatrix

variable (P : PointMatrix R) {ξ η : GNS.space R}

theorem test_add (f g : 𝓢(Point 2, ℂ)) (hx : Smooth R ξ) :
    P.field (f+g) ξ = P.field f ξ + P.field g ξ := by
  refine Band.eq_of_proj (spectrum R) fun m => ?_
  change project R m _ = project R m _
  rw [map_add, P.field_row _ hx, P.field_row _ hx, P.field_row _ hx, P.row_add, add_apply]

theorem test_smul (c : ℂ) (f : 𝓢(Point 2, ℂ)) (hx : Smooth R ξ) :
    P.field (c • f) ξ = c • P.field f ξ := by
  refine Band.eq_of_proj (spectrum R) fun m => ?_
  change project R m _ = project R m _
  rw [map_smul, P.field_row _ hx, P.field_row _ hx, P.row_smul, smul_apply]

def test (hx : Smooth R ξ) : 𝓢(Point 2, ℂ) →L[ℂ] GNS.space R := by
  let L : 𝓢(Point 2, ℂ) →ₗ[ℂ] GNS.space R := {
    toFun := fun f => P.field f ξ
    map_add' := fun f g => P.test_add f g hx
    map_smul' := fun c f => P.test_smul c f hx }
  refine ⟨L, continuous_of_continuousAt_zero L ?_⟩
  change Tendsto L (𝓝 0) (𝓝 (L 0))
  rw [map_zero]
  refine squeeze_zero_norm
    (a := fun f => P.constant 0 * Oscillation.testSize 5 f * graphNorm 3 ξ)
    (fun f => P.loss f hx 0) ?_
  have ht := ((Oscillation.continuous_testSize (F := ℂ) 5).tendsto 0).const_mul (P.constant 0)
  simpa only [map_zero, mul_zero, zero_mul] using ht.mul_const (graphNorm 3 ξ)

theorem test_apply (hx : Smooth R ξ) (f : 𝓢(Point 2, ℂ)) : P.test hx f = P.field f ξ := rfl

theorem test_continuous (hx : Smooth R ξ) : Continuous fun f => P.field f ξ :=
  (P.test hx).continuous

theorem test_zero (hx : Smooth R ξ) : P.field 0 ξ = 0 := map_zero (P.test hx)

theorem test_sub (f g : 𝓢(Point 2, ℂ)) (hx : Smooth R ξ) :
    P.field (f-g) ξ = P.field f ξ - P.field g ξ := map_sub (P.test hx) f g

theorem test_tendsto {ι : Type*} {l : Filter ι} {u : ι → 𝓢(Point 2, ℂ)} {f : 𝓢(Point 2, ℂ)}
    (ht : Tendsto u l (𝓝 f)) (hx : Smooth R ξ) (k : ℕ) :
    Tendsto (fun n => graphNorm k (P.field (u n) ξ - P.field f ξ)) l (𝓝 0) := by
  have hs := ((Oscillation.continuous_testSize (F := ℂ) (k+5)).tendsto 0).comp
    (show Tendsto (fun n => u n - f) l (𝓝 0) by simpa only [sub_self] using ht.sub_const f)
  have hb := (hs.const_mul (P.constant k)).mul_const (graphNorm (k+3) ξ)
  simp only [map_zero, mul_zero, zero_mul] at hb
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hb
  rw [← P.test_sub _ _ hx]
  exact P.loss _ hx k

theorem closable (f : 𝓢(Point 2, ℂ)) : (P.operator f).IsClosable :=
  (P.controlled f).closable (spectrum R)

theorem closed (f : 𝓢(Point 2, ℂ)) : (P.operator f).closure.IsClosed :=
  (P.controlled f).closed (spectrum R)

theorem core (f : 𝓢(Point 2, ℂ)) : (P.operator f).closure.HasCore (domain R) :=
  (P.controlled f).core (spectrum R)

def Hermitian : Prop :=
  ∀ y m n ξ η, ⟪ξ, P.block y m n η⟫_ℂ = ⟪P.block y n m ξ, η⟫_ℂ

variable {P} (hp : P.Hermitian)

include hp

theorem Hermitian.smear {f g : 𝓢(Point 2, ℂ)} (hg : ∀ q, g q = conj (f q))
    (m n : ℕ) (ξ η : GNS.space R) :
    ⟪ξ, P.smear f m n η⟫_ℂ = ⟪P.smear g n m ξ, η⟫_ℂ :=
  Oscillation.operator_hermitian (spectrum R) m n (fun y => P.block y m n)
    (P.continuous m n) (fun y => P.bound y m n) (fun y => P.block y n m)
    (P.continuous n m) (fun y => P.bound y n m) (fun y => hp y m n) hg ξ η

theorem Hermitian.pair (f : 𝓢(Point 2, ℂ)) (hx : Smooth R ξ) (hy : Smooth R η) :
    ⟪ξ, P.field f η⟫_ℂ = ⟪P.field (Oscillation.conjugate f) ξ, η⟫_ℂ :=
  (P.controlled f).pairing (spectrum R) (P.controlled _)
    (hp.smear (Oscillation.conjugate_apply f)) hx hy

theorem Hermitian.formal (f : 𝓢(Point 2, ℂ)) :
    (P.operator (Oscillation.conjugate f)).IsFormalAdjoint (P.operator f) :=
  (P.controlled f).formal_adjoint (spectrum R) (P.controlled _)
    (hp.smear (Oscillation.conjugate_apply f))

theorem Hermitian.symmetric (f : RealTest) :
    (P.operator (Oscillation.complexify f)).IsFormalAdjoint (P.operator (Oscillation.complexify f)) := by
  simpa only [Oscillation.conjugate_complexify] using hp.formal (Oscillation.complexify f)

theorem Hermitian.closure (f : RealTest) :
    (P.operator (Oscillation.complexify f)).closure.IsFormalAdjoint
      (P.operator (Oscillation.complexify f)).closure :=
  (P.controlled _).closure_symmetric (spectrum R)
    (hp.smear (fun q => (Complex.conj_ofReal (f q)).symm))

end PointMatrix

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {Δ : ℝ} {a : ℕ → ℝ} {h : IsMagneticCFTLimit ν z μ R Δ}
    {p : NormalizationTest} {ha : IsVanishingMesh a}

theorem Source.hermitian (D : Source h p ha) (M : Unit.Model μ R p) (i j : Fin 3) :
    (D.matrix M i j).Hermitian := fun y => D.block_hermitian M y i j

end StressTensor.IsingIII.RealTime
end
