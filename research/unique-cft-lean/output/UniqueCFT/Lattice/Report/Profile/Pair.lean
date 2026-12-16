module

public import UniqueCFT.Lattice.Report.Profile.Mark
public import UniqueCFT.Analysis.Rigidity.Profile.Mesh
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.BilinearMap

/-! An algebra-valued pair of marks on the original lattice. The
inverse transfer acts on both slots before the point is sampled.
The coefficient algebra need not have a multiplicative norm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open QFTModel.Ising3D Null Rigidity.Profile

def unitPoint : Point (Fin 3) := ![1,0,0]

variable {A Y E : Type} [CommRing A] [Algebra ℝ A] [AddCommGroup E] [Module A E]
    (ℓ : Arc.Local A Y →ₗ[A] A) (J : E →ₗ[A] Arc.Local A Y) (C : E ≃ₗ[A] E)

def vacuumGrid (z : Site) : E →ₗ[A] E →ₗ[A] A :=
  LinearMap.mk₂ A (fun u v => ℓ (Arc.prod A Y (J u) (shiftA A Y z (J v))))
    (by intros; simp only [map_add,LinearMap.add_apply])
    (by intros; simp only [map_smul,LinearMap.smul_apply])
    (by intros; simp only [map_add])
    (by intros; simp only [map_smul])

def pairSample (n : ℕ) (p : Point (Fin 3)) (j : ℕ) : E →ₗ[A] E →ₗ[A] A :=
  let T := C.symm.toLinearMap ^ j
  (vacuumGrid ℓ J (cell n j p)).compl₁₂ T T

theorem pairSample_apply (n : ℕ) (p : Point (Fin 3)) (j : ℕ) (u v : E) :
    pairSample ℓ J C n p j u v =
      ℓ (Arc.prod A Y (J ((C.symm.toLinearMap ^ j) u))
        (shiftA A Y (cell n j p) (J ((C.symm.toLinearMap ^ j) v)))) := rfl

end UniqueCFT.Report.Profile
end
