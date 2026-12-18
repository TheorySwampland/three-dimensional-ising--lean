module

public import StressTensor.Orbit.Basic

/-! A coincidence observable along a single orbit of the two mirrors. -/

@[expose] public section
noncomputable section
namespace StressTensor.Route

open QFTModel.Ising3D StressTensor.Orbit StressTensor.Separation

def orbitReading (a : Fin 4) (x : Site) (σ : SpinConfiguration) : ℝ :=
  ∑ g : Fin 4, spinValue σ (orbitSite g x) * spinValue σ (orbitSite (op g a) x)

end StressTensor.Route
end
