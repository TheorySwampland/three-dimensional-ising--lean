module

public import StressTensor.Ward.Quadratic.Remainder
public import StressTensor.Ward.Limit
import Mathlib.Tactic.Linarith

/-! A quadratic jet is zero outside the support of the prescribed
velocity. For the remaining Taylor error the original displacement
still acts in the interior, even when the center is far away. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward.Quadratic

open QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)

open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius_cast)

def Supported (R : ℝ) (v : Fin 3 → RealTest) : Prop :=
  ∀ d, ∀ x ∈ tsupport (v d : Point 2 → ℝ), ‖x‖ ≤ R / 16

/-- At a distant center, every nonzero coefficient remains near the
physical support of the source. -/
def Remote (R : ℝ) (U : ℝ → Site → Variation) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ o, R / 16 < ‖latticePoint a o‖ →
    ∀ i, R / 16 < ‖latticePoint a i‖ → (U a o).1 i = 0 ∧ (U a o).2 i = 0

variable {R : ℝ} {v : Fin 3 → RealTest} {x : Point 2}

theorem physical_norm {a : ℝ} (ha : 0 < a) (i : Site) :
    ‖latticePoint a i‖ = a * latticeRadius i := by
  have h := offset_norm ha 0 i
  simpa only [offset, sub_zero, show latticePoint a 0 = 0 by ext; simp [latticePoint]] using h

namespace Supported

variable (hv : Supported R v)
include hv

theorem outside (hx : R / 16 < ‖x‖) (d : Fin 3) :
    x ∉ tsupport (v d : Point 2 → ℝ) := fun h => hx.not_ge (hv d _ h)

theorem div_outside (hx : R / 16 < ‖x‖) :
    x ∉ tsupport (divergence v : Point 2 → ℝ) := by
  have he : tsupport (divergence v : Point 2 → ℝ) ⊆ Metric.closedBall 0 (R / 16) := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! h
    have hu : y ∉ ⋃ i, tsupport (v i : Point 2 → ℝ) := by
      simp only [Set.mem_iUnion, not_exists]
      exact hv.outside h
    exact hy (by rw [← trace_strain, strain_zero v hu, Matrix.trace_zero])
  exact fun h => hx.not_ge (by simpa only [Metric.mem_closedBall, dist_zero_right] using he h)

theorem coefficient_zero (hx : R / 16 < ‖x‖) (d : Fin 3) (y : Point 2) :
    coefficient (v d) x y 2 = 0 := by
  have he : iteratedFDeriv ℝ 2 (v d) x = 0 := by
    by_contra hn
    exact hv.outside hx d (support_iteratedFDeriv_subset 2 hn)
  rw [coefficient, he]
  rfl

theorem quadratic_zero (a Δ : ℝ) (o : Site) (ho : R / 16 < ‖latticePoint a o‖) :
    quadratic a Δ v o = 0 := by
  have hg := fderiv_of_notMem_tsupport ℝ (hv.div_outside ho)
  refine Prod.ext (funext fun i => funext fun d => ?_) (funext fun i => ?_)
  · simp [quadratic, hv.coefficient_zero ho]
  simp [quadratic, hg]

theorem quadratic_remote (Δ : ℝ) : Remote R (fun a => quadratic a Δ v) := by
  intro a _ o ho i _
  dsimp only
  rw [hv.quadratic_zero _ _ _ ho]
  exact ⟨rfl, rfl⟩

theorem remainder_remote (Δ : ℝ) : Remote R (fun a => remainder a Δ v) := by
  intro a _ o ho i hi
  have hg := fderiv_of_notMem_tsupport ℝ (hv.div_outside ho)
  refine ⟨funext fun d => ?_, ?_⟩
  · simp only [remainder, image_eq_zero_of_notMem_tsupport (hv.outside hi d),
      image_eq_zero_of_notMem_tsupport (hv.outside ho d),
      fderiv_of_notMem_tsupport ℝ (hv.outside ho d), hv.coefficient_zero ho,
      zero_apply, zero_div, zero_add, sub_zero, Pi.zero_apply]
  simp only [remainder, image_eq_zero_of_notMem_tsupport (hv.div_outside hi),
    image_eq_zero_of_notMem_tsupport (hv.div_outside ho), hg, zero_apply, zero_add,
    sub_zero, mul_zero]

end Supported
end StressTensor.Ward.Quadratic
end
