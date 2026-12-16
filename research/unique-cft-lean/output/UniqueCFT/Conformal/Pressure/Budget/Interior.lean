module

public import UniqueCFT.Conformal.Pressure.Budget.Construct
public import UniqueCFT.Conformal.Pressure.UpperRoom
public import UniqueCFT.Geometry.Pulse.Short.Interior

/-! For a pointwise opening there is no dyadic constraint. A single
isolated cap at the width of the platform controls all perturbations
at that point. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Budget

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short PulseWord.Algebra Pulse Isolated Set
open UniqueCFT.Modular.Inclusion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H} {K : Kinematics G} {a : ℝ}

theorem Comparison.upper_room (hc : Comparison G a) (D : CutData K.system)
    (v : Vacuum G.vacuum) (hl : Sweep.PlanarLocal (planeNet G.net))
    (hh : HorizontalRemoval G.net) (ht : ∀ L, RailTests G.net a L)
    (hi : ∀ {ρ : ℝ}, 0 < ρ → ∃ r g, Cheap G ρ r g) : UpperRoom G a := by
  intro L i j e x hx
  obtain ⟨ρ,s,h⟩ := room_of_guarded j.property hx
  obtain ⟨p⟩ := h.platform
  obtain ⟨r,g,hr⟩ := hi h.width
  let q := hr.plate K v hl hh
  refine ⟨G.net.alg (j.val.lower ∪ tails a L), p.roof, q.interval (x := x),
    _, lower_le G.net (i := i.val) (b := j.val) e, q.interval_open, q.interval_mem h.width,
    q.normalize p D v (plateTests K v (ht L) p j.property) (hc.compares q rfl rfl rfl p), ?_⟩
  exact ⟨sub_nonneg.mpr p.above,p.continuous.sub j.val.g_cont,_,p.rise⟩

end UniqueCFT.Entropy.Pressure.Budget
end
