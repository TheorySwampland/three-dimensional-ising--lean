module

public import StressTensor.IsingIII.Collision.Pullback.Main
import NonzeroQFT.AngularDensityUniqueness
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! At fixed scale the collision charge measures a single difference
of two four-point charges. No values at other configurations enter. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Collision.Pullback

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open scoped ContDiff Topology
open ConstructiveQFT.Model.Ising3D.ScalingLimit (isOpen_setOf_injective_config)

variable {μ : FieldLaw} {K : CorrelationKernel} {m : ℕ} {t : ℝ} {x : Space}

/-- Exact pullback at the two placements, with their common scalar factor. -/
theorem charge_eq (hK : RepresentsSeparatedMoments μ K) (Δ : ℝ)
    (hi : ∀ b, Function.Injective (place b t x)) :
    charge m t (contrast K Δ t) x =
      (((2 * t) ^ (2 * Δ) / (2 * t) ^ 3 : ℝ) : ℂ) * ((2 * t : ℝ) : ℂ) ^ m *
        ((∑ j, D_m m K (place false t x) j null) -
          ∑ j, D_m m K (place true t x) j null) := by
  obtain ⟨_, _, hs⟩ := hK
  have hk (b : Bool) : ContDiffAt ℝ m (K 4) (place b t x) :=
    ((hs 4).1.contDiffAt ((isOpen_setOf_injective_config 2 4).mem_nhds (hi b))).of_le
      (by simp)
  let c := (2 * t) ^ (2 * Δ) / (2 * t) ^ 3
  have he : contrast K Δ t = fun y =>
      c * K 4 (place false t y) - c * K 4 (place true t y) :=
    funext fun _ => mul_sub _ _ _
  have hd (b : Bool) : ContDiffAt ℝ m (fun y => c * K 4 (place b t y)) x :=
    contDiffAt_const.mul ((hk b).comp x (placement b t).contDiff.contDiffAt)
  rw [he, charge_sub (hd false) (hd true), mul_sub]
  simp only [charge, jet_place (hk false), jet_place (hk true), ← Finset.mul_sum]
  rfl

/-- Vanishing at the two separated four-point configurations suffices. -/
theorem zero_of_sum (hK : RepresentsSeparatedMoments μ K) (Δ : ℝ)
    (hi : ∀ b, Function.Injective (place b t x))
    (hv : ∀ b, (∑ j, D_m m K (place b t x) j null) = 0) :
    charge m t (contrast K Δ t) x = 0 := by
  rw [charge_eq hK Δ hi, hv false, hv true, sub_self, mul_zero]

/-- If the charge of the contrast is nonzero, one placement has nonzero charge. -/
theorem exists_nonzero (hK : RepresentsSeparatedMoments μ K) (Δ : ℝ)
    (hi : ∀ b, Function.Injective (place b t x))
    (h : charge m t (contrast K Δ t) x ≠ 0) :
    ∃ b, (∑ j, D_m m K (place b t x) j null) ≠ 0 := by
  by_contra! hz
  exact h (zero_of_sum hK Δ hi hz)

end StressTensor.IsingIII.Collision.Pullback
end
