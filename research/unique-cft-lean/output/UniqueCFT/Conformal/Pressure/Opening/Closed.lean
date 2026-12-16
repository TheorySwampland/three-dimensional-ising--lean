module

public import UniqueCFT.Conformal.Pressure.Opening.Inside
public import UniqueCFT.Entropy.Pulse.Short.Seam
public import UniqueCFT.Entropy.Pulse.Cap
import Mathlib.Tactic.Linarith

/-! A regular box is the full relative commutant left by its
exterior. A nested regular rectangular annulus remains closed after
adding the inner box. The only seam used here is the horizontal base. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short Set PulseWord.Algebra
open UniqueCFT.Modular.Inclusion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {w W : ℝ}

private theorem inside_box (hw : w < W) :
    Geometry.Pulse.Short.box w ⊆ Geometry.Pulse.Short.box W :=
  fun _ hz => ⟨⟨(neg_lt_neg hw).trans hz.1.1,hz.1.2.trans hw⟩,hz.2.1,hz.2.2.trans hw⟩

private theorem regular_box (hw : 0 < w) :
    interior (closure (Geometry.Pulse.Short.box w)) = Geometry.Pulse.Short.box w := by
  rw [Geometry.Pulse.Short.box,closure_rectangle (neg_lt_self hw) hw]
  change interior (Complex.equivRealProdCLM.toHomeomorph ⁻¹'
    (Icc (-w) w ×ˢ Icc 0 w)) = _
  rw [← Homeomorph.preimage_interior,interior_prod_eq,interior_Icc,interior_Icc]
  rfl

private theorem box_exterior (hw : 0 < w) (hw' : w < W) {z : ℂ}
    (hz : z ∈ (closure (Geometry.Pulse.Short.box W \ closure (Geometry.Pulse.Short.box w)))ᶜ)
    (hn : z.im ≠ 0) :
    z ∈ (closure (Geometry.Pulse.Short.box W))ᶜ ∪ Geometry.Pulse.Short.box w := by
  let A := Geometry.Pulse.Short.box W \ closure (Geometry.Pulse.Short.box w)
  have ho : IsOpen (closure A)ᶜ := isClosed_closure.isOpen_compl
  apply or_iff_not_imp_left.mpr
  rw [mem_compl_iff,not_not]
  intro he
  have hi : z ∈ closure (Geometry.Pulse.Short.box w) := by
    by_contra hu
    obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp he _
      (ho.inter isClosed_closure.isOpen_compl) ⟨hz,hu⟩
    exact hy.1 (subset_closure ⟨hy',hy.2⟩)
  have hW : z ∈ Geometry.Pulse.Short.box W := by
    rw [box_closed hw] at hi
    exact ⟨abs_lt.mp (hi.1.trans_lt hw'),hi.2.1.lt_of_ne hn.symm,hi.2.2.trans_lt hw'⟩
  rw [← regular_box hw]
  exact interior_maximal (show (closure A)ᶜ ∩ Geometry.Pulse.Short.box W ⊆
      closure (Geometry.Pulse.Short.box w) from fun _ hx =>
        of_not_not fun h => hx.1 (subset_closure ⟨hx.2,h⟩))
    (ho.inter (open_rectangle _ _ _)) ⟨hz,hW⟩

theorem box_piece (G : Ground H) (hh : HorizontalRemoval G.net) (hw : 0 < w)
    (hd : (planeNet G.net (Geometry.Pulse.Short.box w)).commutant ≤
      planeNet G.net (closure (Geometry.Pulse.Short.box w))ᶜ) :
    G.net.alg (develop (Geometry.Pulse.Short.box w)) = Aperture.piece G.net w 0 := by
  have hb : develop (Geometry.Pulse.Short.box w) ⊆ region 0 := by
    rw [show region (0 : Profile) = develop (above 0) from
      (region_const 0).trans (develop_above_plane 0).symm]
    exact develop_mono (fun _ hz => hz.2.1)
  refine le_antisymm ((G.net.mono (subset_inter hb Subset.rfl)).trans
    (Aperture.inner G.locality w 0)) ?_
  rw [planeNet_open _ (show IsOpen (Geometry.Pulse.Short.box w) from open_rectangle _ _ _),
    planeNet_open _ isClosed_closure.isOpen_compl] at hd
  exact (anti (hd.trans (Aperture.exterior hh (Small.zero hw)))).trans_eq
    (VonNeumannAlgebra.commutant_commutant _)

theorem box_closed_over (G : Ground H) (hh : HorizontalRemoval G.net)
    (_hr : Sweep.PlanarRigid G.vacuum (planeNet G.net)) (hw : 0 < w) (hw' : w < W)
    (hd : (planeNet G.net (Geometry.Pulse.Short.box W \ closure (Geometry.Pulse.Short.box w))).commutant ≤
      planeNet G.net (closure (Geometry.Pulse.Short.box W \ closure (Geometry.Pulse.Short.box w)))ᶜ) :
    ClosedOver (G.net.alg (develop (Geometry.Pulse.Short.box W \ closure (Geometry.Pulse.Short.box w))))
      (G.net.alg (develop (Geometry.Pulse.Short.box w))) := by
  let A := Geometry.Pulse.Short.box W \ closure (Geometry.Pulse.Short.box w)
  have ha : IsOpen A := (open_rectangle _ _ _).sdiff isClosed_closure
  have hb : IsOpen (Geometry.Pulse.Short.box w) := open_rectangle _ _ _
  rw [← planeNet_open _ ha,← planeNet_open _ hb]
  have hi : Disjoint A (Geometry.Pulse.Short.box w) :=
    disjoint_left.mpr fun _ hz hu => hz.2 (subset_closure hu)
  have hs : Disjoint (closure (Geometry.Pulse.Short.box W))ᶜ A :=
    disjoint_compl_left.mono_right (sdiff_subset.trans subset_closure)
  have ht : Disjoint (closure (Geometry.Pulse.Short.box W))ᶜ (Geometry.Pulse.Short.box w) :=
    disjoint_compl_left.mono_right ((inside_box hw').trans subset_closure)
  refine closedOver_of_rejoin (planeNet_local _ G.locality hi) (planeNet_local _ G.locality ht)
    (le_antisymm (join_le.mpr ⟨planeNet_local _ G.locality hs,
      planeNet_local _ G.locality hi.symm⟩) ?_)
  exact hd.trans (hh.join isClosed_closure.isOpen_compl isClosed_closure.isOpen_compl hb
    (fun _ hz => box_exterior hw hw' hz))

end UniqueCFT.Entropy.Pulse
end
