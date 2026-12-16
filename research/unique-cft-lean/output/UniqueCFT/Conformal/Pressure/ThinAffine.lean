module

public import UniqueCFT.Conformal.Pressure.Opening.Limit
public import UniqueCFT.Conformal.Pressure.Opening.Probe
public import UniqueCFT.Conformal.Pressure.Opening.Inside
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Full rectangular price for a signed Lipschitz background. Neither
the magnitude of the background nor the size of its support is
restricted. The marked window stays fixed while both tails are clipped. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short Set
open PulseWord.Algebra Pulse UniqueCFT.Modular.Inclusion
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H} {K : Kinematics G}
    {w : ℝ} {f g : Profile}

namespace Pressure.Budget

theorem fixed_opening (K : Kinematics G) (v : Vacuum G.vacuum)
    (hl : Sweep.PlanarLocal (planeNet G.net))
    (hh : HorizontalRemoval G.net) (hr : Sweep.PlanarRigid G.vacuum (planeNet G.net))
    (hc : IsolatedCost G.vacuum (planeNet G.net)) (hw : 0 < w) :
    FixedOpening G.vacuum (oppositeCut G.net 0) (G.net.alg (rest w))
      (planeNet G.net (opening w)) (planeNet G.net (probe (8*w))) := by
  obtain ⟨he,hs⟩ := probe_join G hh hr hw
  have hj := window_join K hh hr hw
  have ha : Apart (planeNet G.net (opening w)) (oppositeCut G.net 0) :=
    (le_join_left _ _).trans_eq hj
  have hb : Apart (planeNet G.net (opening w)) (G.net.alg (rest w)) := by
    rw [rest_eq]
    exact hl.locality (rest_opening w).symm
  refine ⟨rest_apart G _,ha.join_right hb,hj,(le_join_right _ _).trans_eq he,
    he,hs,?_,?_,probe_test hl (by positivity),rest_test hl hw,probe_finite K v hc hw⟩
  · exact Notch.plane_cyclic G _ (probe_open _)
      ⟨⟨0,w/64⟩,⟨by change -(8*w/16) < 0; linarith only [hw],
        by change 0 < 8*w/16; positivity⟩,by change 0 < w/64; positivity,
        by change w/64 < 8*w/256; linarith only [hw]⟩
  · rw [rest_eq]
    apply Notch.plane_cyclic G _ (remainder_open _)
    exact ⟨⟨0,2*w⟩,(rest_rectangle hw).mpr ⟨by change 0 < 2*w; positivity,
      .inr (show w < 2*w by linarith only [hw])⟩⟩

end Pressure.Budget

namespace Pulse.ThinPlane

variable (p : ThinPlane G) (D : CutData K.system) (v : Vacuum G.vacuum)
    (hh : HorizontalRemoval G.net) (hr : Sweep.PlanarRigid G.vacuum (planeNet G.net))
    (hp : Propagates G.net)
    (hct : ∀ {V : Set Point}, IsOpen V → ∀ σ : Slice,
      (∀ x ∈ V, ∀ y ∈ σ.graph, ¬spacelike x y → y ∈ V) → Nonempty (CompactTests G.net V))
    (hc : IsolatedCost G.vacuum (planeNet G.net))

include p D v hh hr hp hct hc

theorem affine (hg : AffineRemote w g) (hf : Small w f) :
    Nonempty (AffineTest G.vacuum (Aperture.piece G.net w f) (Aperture.piece G.net w 0)
      (G.net.alg (leftover w g)) (G.net.alg (leftover w 0))) := by
  have hw := hf.pos
  exact p.affine_of_fixed D v hh hr hp hct
    (Pressure.Budget.fixed_opening K v p.planar hh hr hc hw)
    (Pressure.Budget.upper_cover hh (by positivity : 0 < 8*w)
      (fun x hx => by linarith only [hf.support x hx,hw])
      (fun x => by linarith only [hf.height x])) hg hf

theorem affine_price (hg : AffineRemote w g) (hf : Small w f) :
    let P := Aperture.piece G.net w f
    let Q := Aperture.piece G.net w 0
    chargeAt G.vacuum P Q (G.net.alg (leftover w g)) =
      chargeAt G.vacuum P Q (G.net.alg (leftover w 0)) ∧
    chargeAt G.vacuum P Q (G.net.alg (leftover w 0)) ≠ ⊤ := by
  obtain ⟨h⟩ := p.affine D v hh hr hp hct hc hg hf
  have hi : Aperture.piece G.net w f ≤ Aperture.piece G.net w 0 :=
    cap_anti (Pressure.oppositeCut_mono _ hf.nonneg) _
  exact ⟨h.eq v hi,h.finite v hi⟩

end Pulse.ThinPlane
end UniqueCFT.Entropy
end
