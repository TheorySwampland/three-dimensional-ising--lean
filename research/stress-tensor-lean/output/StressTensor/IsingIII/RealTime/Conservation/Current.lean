module

public import StressTensor.IsingIII.RealTime.Conservation.Slab
public import StressTensor.IsingIII.RealTime.Integral

/-! The real-time point current tested between heat vectors. Its
ordinary derivative in time equals minus i times the Euclidean time
derivative, while spatial derivatives are unchanged at the cut. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Conservation

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain (energy hasDerivAt_energy)
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero join_succ foot foot_join join_foot)
open scoped Topology InnerProductSpace ComplexConjugate SchwartzMap

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
    (D : Source h p ha) (M : Unit.Model μ R p)

def backward (x : Point 2) (ξ : GNS.space R) := (evolution R).U (-(x 0)) ξ

def base (x : Point 2) := join 0 (foot x)

def current (i j : Fin 3) (ξ η : GNS.space R) (x : Point 2) :=
  ⟪backward x ξ, D.gap M (foot x) i j zero_lt_two zero_lt_two (backward x η)⟫_ℂ

theorem current_wave (i j : Fin 3) (ξ η : GNS.space R) (x : Point 2) :
    current D M i j ξ η x =
      (D.matrix M i j).wave ((timeHeat R).T 2 ξ) ((timeHeat R).T 2 η) (foot x,x 0) :=
  by
    rw [(D.matrix M i j).wave_heat zero_lt_two zero_lt_two
      (fun y => D.gap M y i j zero_lt_two zero_lt_two)
      (D.compression M i j zero_lt_two zero_lt_two) ξ η (foot x,x 0)]
    rfl

theorem current_continuous (i j : Fin 3) (ξ η : GNS.space R) :
    Continuous (current D M i j ξ η) := by
  rw [show current D M i j ξ η = _ from funext (current_wave D M i j ξ η)]
  exact ((D.matrix M i j).wave_continuous (smooth_heat (spectrum R) zero_lt_two ξ)
    (smooth_heat (spectrum R) zero_lt_two η)).comp
      (Diamond.Domain.Magnetic.Plane.continuous_foot.prodMk (continuous_apply 0))

theorem backward_time (x : Point 2) (s : ℝ) (ξ : GNS.space R) :
    backward (x + s • Pi.single 0 1) ξ = (evolution R).U (-s) (backward x ξ) := by
  rw [backward, backward, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
    ← ContinuousLinearMap.comp_apply, ← (evolution R).add, neg_add_rev]

theorem foot_time (x : Point 2) (s : ℝ) : foot (x + s • Pi.single 0 1) = foot x := by
  funext k
  simp [foot]

theorem current_time (i j : Fin 3) (ξ η : GNS.space R) (x : Point 2) :
    HasLineDerivAt ℝ (current D M i j ξ η)
      (-Complex.I * lineDeriv ℝ (slice D M i j (backward x ξ) (backward x η))
        (base x) (Pi.single 0 1)) x (Pi.single 0 1) := by
  rw [base, (slice_time D M i j (backward x ξ) (backward x η) (foot x)).lineDeriv]
  unfold HasLineDerivAt
  apply (orbit_slope (D.gap M (foot x) i j one_pos one_pos) (backward x ξ)
    (backward x η)).congr_of_eventuallyEq
  refine Eventually.of_forall fun s => ?_
  change current D M i j ξ η (x + s • Pi.single 0 1) = _
  rw [current, foot_time, backward_time, backward_time,
    D.gap_shorten M _ i j zero_lt_two zero_lt_two one_pos one_pos one_le_two one_le_two,
    show (2:ℝ) - 1 = 1 by norm_num]

theorem backward_space (x : Point 2) (k : Fin 2) (s : ℝ) (ξ : GNS.space R) :
    backward (x + s • Pi.single k.succ 1) ξ = backward x ξ := by
  simp [backward]

theorem base_space (x : Point 2) (k : Fin 2) (s : ℝ) :
    base (x + s • Pi.single k.succ 1) = base x + s • Pi.single k.succ 1 := by
  funext i
  cases i using Fin.cases <;> simp [base, foot]

theorem current_space (i j : Fin 3) (ξ η : GNS.space R) (x : Point 2) (k : Fin 2) :
    HasLineDerivAt ℝ (current D M i j ξ η)
      (lineDeriv ℝ (slice D M i j (backward x ξ) (backward x η))
        (base x) (Pi.single k.succ 1)) x (Pi.single k.succ 1) := by
  have hd := slice_direction D M i j (backward x ξ) (backward x η)
    (foot x) (Pi.single k.succ 1)
  unfold HasLineDerivAt at hd ⊢
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  change current D M i j ξ η (x + s • Pi.single k.succ 1) =
    slice D M i j (backward x ξ) (backward x η) (base x + s • Pi.single k.succ 1)
  rw [← base_space, base, slice_zero, current, backward_space, backward_space]

theorem current_direction (i j : Fin 3) (ξ η : GNS.space R) (x : Point 2) (k : Fin 3) :
    HasLineDerivAt ℝ (current D M i j ξ η)
      (lineDeriv ℝ (current D M i j ξ η) x (Pi.single k 1)) x (Pi.single k 1) := by
  cases k using Fin.cases with
  | zero =>
    have hd := current_time D M i j ξ η x
    rwa [hd.lineDeriv]
  | succ k =>
    have hd := current_space D M i j ξ η x k
    rwa [hd.lineDeriv]

theorem current_conserved (j : Fin 3) (ξ η : GNS.space R) (x : Point 2) :
    lineDeriv ℝ (current D M 0 j ξ η) x (Pi.single 0 1) =
      ∑ k : Fin 2, lineDeriv ℝ (current D M k.succ j ξ η) x (Pi.single k.succ 1) := by
  rw [(current_time D M 0 j ξ η x).lineDeriv, neg_mul]
  simp_rw [fun k => (current_space D M k.succ j ξ η x k).lineDeriv]
  exact neg_eq_of_add_eq_zero_right
    (slice_divergence D M j (backward x ξ) (backward x η) (foot x))

end StressTensor.IsingIII.RealTime.Conservation
end
