module

public import UniqueCFT.Conformal.Pressure.ThinRectangle
public import UniqueCFT.Conformal.Pressure.Opening.Transfer
public import UniqueCFT.Conformal.Pressure.AffineCapture
public import UniqueCFT.Entropy.Pulse.Short.AffineRejoin

/-! For an unbounded signed background the two truncations give
different one-sided approximations. On the positive side, one fixed
opening controls all finite exteriors, and the same transfer applies
to the limiting exterior. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short Set Filter
open PulseWord.Algebra UniqueCFT.Modular.Inclusion Pressure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {K : Kinematics G} {N : Net H} {w : ℝ} {f g b : Profile}
    {J E : VonNeumannAlgebra H}

theorem leftover_anti (N : Net H) (w : ℝ) (h : f ≤ g) :
    N.alg (leftover w g) ≤ N.alg (leftover w f) :=
  N.mono (inter_subset_inter (region_anti h) Subset.rfl)

theorem affine_approx
    (hct : ∀ {V : Set Point}, IsOpen V → ∀ σ : Slice,
      (∀ x ∈ V, ∀ y ∈ σ.graph, ¬spacelike x y → y ∈ V) → Nonempty (CompactTests N V))
    (h : AffineRemote w g) : Approximable (N.alg (leftover w g)) := by
  obtain ⟨σ,hσ⟩ := h.rest_on_section
  exact RailTests.approx (hct (leftover_open w g) σ hσ)

namespace ThinPlane

variable [TopologicalSpace.SeparableSpace H] (p : ThinPlane G)
    (D : CutData K.system) (v : Vacuum G.vacuum)
    (hh : HorizontalRemoval G.net) (hr : Sweep.PlanarRigid G.vacuum (planeNet G.net))
    (hp : Propagates G.net)
    (hct : ∀ {V : Set Point}, IsOpen V → ∀ σ : Slice,
      (∀ x ∈ V, ∀ y ∈ σ.graph, ¬spacelike x y → y ∈ V) → Nonempty (CompactTests G.net V))
    (d : FixedOpening G.vacuum (oppositeCut G.net 0) (G.net.alg (leftover w 0)) J E)

include D v hh hr hp d

private theorem relative (hg : AffineRemote w g) (hn : 0 ≤ g) :
    join (cap (join (oppositeCut G.net 0) E) (G.net.alg (leftover w 0)))
      (G.net.alg (leftover w g)) = cap (oppositeCut G.net g) E := by
  apply d.relative v (oppositeCut_mono _ hn) (leftover_anti _ _ hn)
  rw [Pressure.Budget.commutant_opposite D hg.continuous hg.subquadratic]
  have he := Aperture.affine_rejoin D hh hr hp hg (Small.zero hg.pos)
  rw [add_zero] at he
  exact he

include hct p

theorem affine_of_fixed (hc : oppositeCut G.net f ≤ join (oppositeCut G.net 0) E)
    (hg : AffineRemote w g) (hf : Small w f) :
    Nonempty (AffineTest G.vacuum (Aperture.piece G.net w f) (Aperture.piece G.net w 0)
      (G.net.alg (leftover w g)) (G.net.alg (leftover w 0))) := by
  let a : Profile := fun x => max 0 (g x)
  let b : Profile := fun x => min 0 (g x)
  have ha : 0 ≤ a := fun _ => le_max_left _ _
  have hb : b ≤ 0 := fun _ => min_le_left _ _
  obtain ⟨r,hr',hr₀,hra,hlim⟩ := hg.positive.higher G.net ha
  obtain ⟨s,hs',hbs,_,hlim'⟩ := hg.negative.lower G.net hb
  let C := cap (join (oppositeCut G.net 0) E) (G.net.alg (leftover w 0))
  have he : Apart C E := anti ((le_join_right (oppositeCut G.net 0) E).trans
    (le_join_left _ _))
  let down : FromAbove G.vacuum (Aperture.piece G.net w f) (Aperture.piece G.net w 0)
      (G.net.alg (leftover w a)) (G.net.alg (leftover w 0)) :=
    { core := C
      opening := E
      wedge := oppositeCut G.net a
      test := fun n => G.net.alg (leftover w (r n))
      inner := fun n => oppositeCut G.net (r n)
      subset := cap_anti hc _
      rejoin := d.expand_exterior v
      apart := he
      opening_approx := spatial_approximable d.opening_test
      approx := affine_approx hct hg.positive
      finite_approx := fun n => affine_approx hct (hr' n).affine
      finite := d.core_finite v
      lower := fun n => leftover_anti _ _ (hra n)
      upper := fun n => leftover_anti _ _ (hr₀ n)
      inside := fun n => oppositeCut_mono _ (hra n)
      generate := hlim
      relative := relative D v hh hr hp d hg.positive ha
      finite_relative := fun n => relative D v hh hr hp d (hr' n).affine (hr₀ n) }
  let up : FromBelow (G.net.alg (leftover w b)) :=
    { test := fun n => G.net.alg (leftover w (s n))
      inside := fun n => leftover_anti _ _ (hbs n)
      approx := fun n => affine_approx hct (hs' n).affine
      generate := hlim' }
  exact ⟨_,_,leftover_anti _ _ (show g ≤ a from fun _ => le_max_right _ _),
    leftover_anti _ _ (show b ≤ g from fun _ => min_le_right _ _),
    Aperture.disjoint hh (Small.zero hf.pos) _,cap_apart _ _,spatial_approximable d.outer_test,
    down,up,Eventually.of_forall (fun n => p.bracket D v hh hr hp hct (hr' n) hf),
    Eventually.of_forall (fun n => p.bracket D v hh hr hp hct (hs' n) hf)⟩

end ThinPlane
end UniqueCFT.Entropy.Pulse
end
