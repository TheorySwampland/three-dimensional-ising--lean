module

public import UniqueCFT.Lattice.Report.Arc.EdgeDensity
public import UniqueCFT.Analysis.Rigidity.Profile.Coupling
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A marked pair on the original lattice. Input slots are real
finite-dimensional coordinates, and the output chart can be any
linear readout of the finite-ring marker. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open QFTModel.Ising3D Arc Null Rigidity.Profile

variable {V W Z : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def bilinear (g : V →ₗ[ℝ] W →ₗ[ℝ] Z) : V →L[ℝ] W →L[ℝ] Z :=
  LinearMap.toContinuousLinearMap (show V →ₗ[ℝ] (W →L[ℝ] Z) from
    { toFun := fun v => (g v).toContinuousLinearMap
      map_add' := by
        intro v v'
        ext w
        change g (v + v') w = g v w + g v' w
        rw [map_add, LinearMap.add_apply]
      map_smul' := by
        intro a v
        ext w
        change g (a • v) w = a • g v w
        rw [map_smul, LinearMap.smul_apply] })

variable {B H Y : Type} [CommRing B] [Algebra ℝ B] [AddCommGroup H] [Module ℝ H]
    (L : Local B Y →ₗ[B] Mark B H) (D : Mark B H →ₗ[ℝ] Z)
    (J : V →ₗ[ℝ] Local B Y) (U : W →ₗ[ℝ] Local B Y)

def table (z : Site) : V →L[ℝ] W →L[ℝ] Z :=
  bilinear (LinearMap.mk₂ ℝ (fun v w => D (pairAt L (J v) (U w) z))
    (by intros; simp only [pairAt,map_add,LinearMap.add_apply])
    (by intros; simp only [pairAt,map_smul,LinearMap.map_smul_of_tower,LinearMap.smul_apply])
    (by intros; simp only [pairAt,map_add])
    (by intros; simp only [pairAt,map_smul,LinearMap.map_smul_of_tower]))

theorem table_apply (z : Site) (v : V) (w : W) :
    table L D J U z v w = D (L (prod B Y (J v) (shiftA B Y z (U w)))) := rfl

theorem table_sample (v : V) (w : W) (l : Z →ₗ[ℝ] ℝ) :
    (fun z => l (table L D J U z v w)) = sample L (l.comp D) (J v) (U w) := rfl

end UniqueCFT.Report.Profile
end
