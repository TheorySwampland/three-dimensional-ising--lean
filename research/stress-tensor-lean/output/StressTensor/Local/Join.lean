module

public import StressTensor.Local.Adjoint

/-! A Gaussian coupling of two unrelated finite sensor grids. Its
dimension is bounded by the sum of the two ranks. All embedding maps
retain the physical cross-Gram coefficients. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local

open UniqueCFT.Observation
open scoped RealInnerProductSpace

variable {E F H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : E →ₗᵢ[ℝ] H) (V : F →ₗᵢ[ℝ] H)

def commonSpace : Submodule ℝ H :=
  LinearMap.range U.toLinearMap ⊔ LinearMap.range V.toLinearMap

instance : MeasurableSpace (commonSpace U V) := borel _

instance : BorelSpace (commonSpace U V) := ⟨rfl⟩

instance [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] :
    FiniteDimensional ℝ (commonSpace U V) := by
  unfold commonSpace
  infer_instance

def leftSensor : E →ₗᵢ[ℝ] commonSpace U V where
  toLinearMap := U.toLinearMap.codRestrict _ (fun x => Submodule.mem_sup_left ⟨x,rfl⟩)
  norm_map' x := U.norm_map x

def rightSensor : F →ₗᵢ[ℝ] commonSpace U V where
  toLinearMap := V.toLinearMap.codRestrict _ (fun x => Submodule.mem_sup_right ⟨x,rfl⟩)
  norm_map' x := V.norm_map x

@[simp] theorem cross_inner (x : E) (y : F) :
    ⟪leftSensor U V x, rightSensor U V y⟫ = ⟪U x,V y⟫ := rfl

@[simp] theorem cross_dist (x : E) (y : F) :
    dist (leftSensor U V x) (rightSensor U V y) = dist (U x) (V y) := rfl

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [CompleteSpace H]

theorem read_left (v : E) :
    readProjection (rightSensor U V) (leftSensor U V v) = project V (U v) := by
  apply ext_inner_right ℝ
  intro w
  rw [readProjection_inner_left, project_inner, cross_inner]

theorem read_right (v : F) :
    readProjection (leftSensor U V) (rightSensor U V v) = project U (V v) := by
  apply ext_inner_right ℝ
  intro w
  rw [readProjection_inner_left, project_inner]
  rfl

end StressTensor.Local
end
