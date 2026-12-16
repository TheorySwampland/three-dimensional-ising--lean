module

public import UniqueCFT.Conformal.Pressure.Budget.LocalPrice

/-! Finiteness of one opening at each scale gives all pointwise
upper rooms. This construction does not refer to a trajectory or
a common rate for the series of widths. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Budget

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short PulseWord.Algebra Pulse Set
open UniqueCFT.Modular.Inclusion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H} {K : Kinematics G}
    {w a : ℝ} (v : Vacuum G.vacuum) (hl : Sweep.PlanarLocal (planeNet G.net))
    (hh : HorizontalRemoval G.net) (hc : IsolatedCost G.vacuum (planeNet G.net))

def finite_budget (K : Kinematics G) (v : Vacuum G.vacuum)
    (hl : Sweep.PlanarLocal (planeNet G.net)) (hh : HorizontalRemoval G.net)
    (hc : IsolatedCost G.vacuum (planeNet G.net)) (hw : 0 < w) :
    FlatBudget G (Icc (-(w/256)) (w/256)) where
  test := G.net.alg (rest w)
  large := G.net.alg (rest (w/2))
  inner := hat w (w/64)
  outer := hat w (w/32)
  width := w/256
  height := w/1024
  positive := div_pos hw (by norm_num)
  cover := hat_cover hw
  window := hat_window K hl hh hw
  spatial := rest_test hl hw
  finite := ne_top_of_le_ne_top (finite_probe K v.unit hw hc)
    (price_to_probe K v hl hh hw (hat_direction hw _) (hat_support _) (hat_size hw))

include v hl hh hc in
theorem Comparison.local_room (h : Comparison G a) (D : CutData K.system)
    (ht : ∀ L, RailTests G.net a L) : UpperRoom G a := by
  intro L i j e x hx
  obtain ⟨ρ,s,hb⟩ := room_of_guarded j.property hx
  obtain ⟨p⟩ := hb.platform
  let d := finite_budget K v hl hh hc (W_pos hb.width)
  let q : Plate G ρ (d.rate * ρ^2) :=
    ⟨W ρ/256,div_pos (W_pos hb.width) (by norm_num),d,
      le_of_eq (mul_div_cancel_right₀ _ (pow_ne_zero _ hb.width.ne')).symm⟩
  refine ⟨G.net.alg (j.val.lower ∪ tails a L), p.roof, q.interval (x := x),
    _, lower_le G.net (i := i.val) (b := j.val) e, q.interval_open, q.interval_mem hb.width,
    q.normalize p D v (plateTests K v (ht L) p j.property) (h.compares q rfl rfl rfl p), ?_⟩
  exact ⟨sub_nonneg.mpr p.above,p.continuous.sub j.val.g_cont,_,p.rise⟩

end UniqueCFT.Entropy.Pressure.Budget
end
