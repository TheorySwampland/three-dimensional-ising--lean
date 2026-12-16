module

public import UniqueCFT.Lattice.Report.Spatial.CubeAction

/-! Concrete generators of the cubic symmetry on the lattice and
on the continuum coordinate space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Spatial.Cube

open QFTInfra.Foundation QFTModel.Ising3D

def axisReflection (i : Fin 3) : Cube := ⟨Equiv.refl _,fun k => decide (k = i)⟩

def exchange (i j : Fin 3) : Cube := ⟨Equiv.swap i j,fun _ => false⟩

theorem axisReflection_act {E : Type*} [Neg E] (i : Fin 3) (x : Fin 3 → E) (k : Fin 3) :
    (axisReflection i).act x k = if k = i then -x k else x k := by
  simp [axisReflection,act,sign]

theorem exchange_act {E : Type*} [Neg E] (i j : Fin 3) (x : Fin 3 → E) (k : Fin 3) :
    (exchange i j).act x k = x (Equiv.swap i j k) := rfl

theorem axisReflection_site (i : Fin 3) (x : Site) (k : Fin 3) :
    (action.motion (axisReflection i)).site x k = if k = i then -x k else x k :=
  axisReflection_act i x k

theorem exchange_site (i j : Fin 3) (x : Site) (k : Fin 3) :
    (action.motion (exchange i j)).site x k = x (Equiv.swap i j k) := rfl

theorem axisReflection_apply (i : Fin 3) (x : Point 2) (k : Fin 3) :
    (action.motion (axisReflection i)).rigid.motion x k = if k = i then -x k else x k := by
  rw [action_apply,axisReflection_act]

theorem exchange_apply (i j : Fin 3) (x : Point 2) (k : Fin 3) :
    (action.motion (exchange i j)).rigid.motion x k = x (Equiv.swap i j k) := by
  rw [action_apply,exchange_act]

end UniqueCFT.Report.Spatial.Cube
end
