module

public import UniqueCFT.Conformal.Pressure.Cost.Addition
public import UniqueCFT.Conformal.Pressure.Cost.Lift
public import UniqueCFT.Conformal.Pressure.Profile

/-! For a fixed detector and a fixed purifying vector, the translated
energy is additive in all bounded continuous nonnegative profiles. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Geometry.Wedge UniqueCFT.Modular.Inclusion
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {K : Kinematics G} {f g : Profile}

theorem direction_add (D : CutData K.system) (hf : Direction f) (hg : Direction g)
    (x : H) :
    cost (directionAxis K (f+g)) x =
      cost (directionAxis K f) x + cost (directionAxis K g) x := by
  apply cost_add (directionAxis_real K hf) (directionAxis_real K hg)
    (directionAxis_real K (hf.add hg)) _ x
  obtain ⟨C,hC⟩ := hf.abs_le
  intro t y
  rw [directionAxis_real K (hf.add hg), directionAxis_real K hf, directionAxis_real K hg,
    (D.product hf.continuous hC hg.allowed).1 t]
  rfl

theorem energy_add (D : CutData K.system) (hf : Direction f) (hg : Direction g)
    {n : ℕ} (x : Carrier n H) :
    energy K n (f+g) x = energy K n f x + energy K n g x := by
  rw [energy, energy, energy, cost_lift (directionAxis_real K (hf.add hg)),
    cost_lift (directionAxis_real K hf), cost_lift (directionAxis_real K hg)]
  simp only [direction_add D hf hg, Finset.sum_add_distrib, mul_add]

end UniqueCFT.Entropy.Pressure
end
