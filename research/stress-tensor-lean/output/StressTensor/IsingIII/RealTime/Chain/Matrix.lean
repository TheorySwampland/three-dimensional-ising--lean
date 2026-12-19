module

public import StressTensor.IsingIII.RealTime.Chain.Heat
public import StressTensor.IsingIII.RealTime.Smear

/-! Physical spectral blocks of a magnetic point on the same Hilbert
space and with the same normalization as the mixed Euclidean word.
The sharp growth estimate is linear. The cubic majorant is only used
to apply the common spacetime smearing theorem. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Chain

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Radial (Ambient localSpace localSpace_mono)
open scoped InnerProductSpace ComplexConjugate

attribute [local instance] Wick.plane_le
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero join_succ foot foot_join join_foot)
open scoped SchwartzMap

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z μ R Δ) {p : NormalizationTest} (ha : IsVanishingMesh a)
    (M : Unit.Model μ R p)
    (y : Place) (m n : ℕ) {s t : ℝ}

def magneticBlock : GNS.space R →L[ℂ] GNS.space R :=
  (undo R m (width m n)).adjoint.comp
    ((magnetic h ha M y (width_pos m n) (width_pos m n)).comp (undo R n (width m n)))

theorem magneticBlock_inner (ξ η : GNS.space R) :
    ⟪ξ, magneticBlock h ha M y m n η⟫_ℂ =
      ⟪undo R m (width m n) ξ, magnetic h ha M y (width_pos m n) (width_pos m n)
        (undo R n (width m n) η)⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

theorem magneticBlock_at (hs : 0 < s) (ht : 0 < t) (ξ η : GNS.space R) :
    ⟪ξ, magneticBlock h ha M y m n η⟫_ℂ =
      ⟪undo R m s ξ, magnetic h ha M y hs ht (undo R n t η)⟫_ℂ := by
  rw [magneticBlock_inner]
  exact magnetic_compatible h ha M y _ _ hs ht
    (by rw [heat_undo m (width_pos m n).le, heat_undo m hs.le])
    (by rw [heat_undo n (width_pos m n).le, heat_undo n ht.le])

theorem magneticBlock_heat (hs : 0 < s) (ht : 0 < t) (ξ η : GNS.space R) :
    ⟪(timeHeat R).T s ξ, magneticBlock h ha M y m n ((timeHeat R).T t η)⟫_ℂ =
      ⟪project R m ξ, magnetic h ha M y hs ht (project R n η)⟫_ℂ := by
  rw [magneticBlock_inner]
  exact magnetic_compatible h ha M y _ _ hs ht
    (by rw [heat_undo m (width_pos m n).le, project_heat m hs.le])
    (by rw [heat_undo n (width_pos m n).le, project_heat n ht.le])

theorem magneticBlock_hermitian (ξ η : GNS.space R) :
    ⟪ξ, magneticBlock h ha M y m n η⟫_ℂ =
      ⟪magneticBlock h ha M y n m ξ, η⟫_ℂ := by
  rw [← inner_conj_symm _ η, magneticBlock_inner,
    magneticBlock_at h ha M y n m (width_pos m n) (width_pos m n), magnetic_hermitian]

theorem magneticBlock_input (η : GNS.space R) :
    magneticBlock h ha M y m n (project R n η) = magneticBlock h ha M y m n η := by
  simp only [magneticBlock, ContinuousLinearMap.comp_apply, undo, project, Band.lift_proj]

theorem magneticBlock_output (η : GNS.space R) :
    project R m (magneticBlock h ha M y m n η) = magneticBlock h ha M y m n η := by
  apply ext_inner_left ℂ
  intro ξ
  rw [project, ← Band.proj_inner, magneticBlock_inner, magneticBlock_inner]
  simp only [undo, Band.lift_proj]

theorem magneticBlock_continuous (ξ : GNS.space R) :
    Continuous (fun q => magneticBlock h ha M q m n ξ) :=
  (undo R m (width m n)).adjoint.continuous.comp
    (magnetic_continuous h ha M (width_pos m n) (width_pos m n) (undo R n (width m n) ξ))

def magneticBlockCost (p : NormalizationTest) :=
  magneticCost h p * Real.exp 1 * Real.exp 1

theorem magneticBlockCost_pos (p : NormalizationTest) : 0 < magneticBlockCost h p :=
  mul_pos (mul_pos (magneticCost_pos h p) (Real.exp_pos _)) (Real.exp_pos _)

/-- A single inverse time gap suffices for the magnetic point. -/
theorem magneticBlock_bound :
    ‖magneticBlock h ha M y m n‖ ≤ magneticBlockCost h p * (1 + (m : ℝ) + n) := by
  have hp := width_pos m n
  have he : 1 ≤ 1 + (m : ℝ) + n := by
    linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
  have hb := magnetic_small h ha M y hp (inv_le_one_of_one_le₀ he)
  have hw : (width m n)⁻¹ = 1 + (m : ℝ) + n := inv_inv _
  rw [hw] at hb
  have hc := magneticCost_pos h p
  apply opNorm_of_matrix (mul_nonneg (magneticBlockCost_pos h p).le (zero_le_one.trans he))
  intro ξ η
  have hl := Band.norm_lift (spectrum R) m hp.le (width_left m n) ξ
  have hr := Band.norm_lift (spectrum R) n hp.le (width_right m n) η
  rw [magneticBlock_inner]
  refine (norm_inner_le_norm _ _).trans ?_
  refine (mul_le_mul hl (((magnetic h ha M y hp hp).le_of_opNorm_le hb _).trans
    (mul_le_mul_of_nonneg_left hr (by positivity))) (norm_nonneg _) (by positivity)).trans_eq ?_
  unfold magneticBlockCost
  ring

def magneticMatrix : PointMatrix R where
  block := magneticBlock h ha M
  cost := magneticBlockCost h p
  nonneg := (magneticBlockCost_pos h p).le
  bound q i j := by
    refine (magneticBlock_bound h ha M q i j).trans
      (mul_le_mul_of_nonneg_left ?_ (magneticBlockCost_pos h p).le)
    exact le_self_pow₀ (by
      linarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j]) (by decide : 3 ≠ 0)
  continuous := magneticBlock_continuous h ha M
  input := magneticBlock_input h ha M
  output := magneticBlock_output h ha M

theorem magneticMatrix_heat (hs : 0 < s) (ht : 0 < t) (ξ η : GNS.space R) :
    ⟪(timeHeat R).T s ξ, (magneticMatrix h ha M).block y m n ((timeHeat R).T t η)⟫_ℂ =
      ⟪project R m ξ, magnetic h ha M y hs ht (project R n η)⟫_ℂ :=
  magneticBlock_heat h ha M y m n hs ht ξ η

abbrev magneticField (f : 𝓢(Point 2, ℂ)) := (magneticMatrix h ha M).field f

theorem magneticField_smooth (f : 𝓢(Point 2, ℂ)) {ξ : GNS.space R} (hx : Smooth R ξ) :
    Smooth R (magneticField h ha M f ξ) :=
  (magneticMatrix h ha M).smooth f hx

theorem magneticField_loss (f : 𝓢(Point 2, ℂ)) {ξ : GNS.space R} (hx : Smooth R ξ) (k : ℕ) :
    graphNorm k (magneticField h ha M f ξ) ≤
      (magneticMatrix h ha M).constant k * Oscillation.testSize (k+5) f * graphNorm (k+3) ξ :=
  (magneticMatrix h ha M).loss f hx k

end StressTensor.IsingIII.RealTime.Chain
end
