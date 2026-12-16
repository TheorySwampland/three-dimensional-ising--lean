module

public import UniqueCFT.Conformal.Pressure.AffineReverse
public import UniqueCFT.Conformal.Pressure.Variation.Plate
public import UniqueCFT.Entropy.Pulse.Variation.Split
public import UniqueCFT.Entropy.Pulse.Variation.Initial
public import UniqueCFT.Entropy.Pulse.Variation.SideJoin

/-!
# Excision of one aperture in a marked segment

The initial planar box is chosen inside the actual middle region.
Two applications of transport from the same regular annulus identify
the full test. The finite local charge then transports relative closure
on the complementary side, so the new segment uses the same remainder.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation.Window

open Geometry.Pulse Geometry.Pulse.Short Geometry.Wedge PulseWord.Algebra Set
open UniqueCFT.Modular.Inclusion
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H}
    {w W d : ℝ} {g f : Profile} {A A' B : Set Point}

omit [TopologicalSpace.SeparableSpace H] in
private theorem assemble {N : Net H} {Ω : H}
    (h : Window d g f A A' B) (v : Vacuum Ω) (hr : (spatialGain Ω).Represents Ω)
    (hh : HorizontalRemoval N) (hg : AffineRemote w g) (hf : Small w f)
    (ho : join (N.alg (opposite g)) (N.alg B) = (N.alg A).commutant)
    (hn : join (N.alg (opposite (g+f))) (N.alg B) = (N.alg A').commutant)
    (he : join (Aperture.piece N w 0) (N.alg (A ∩ Short.outside w)) = N.alg A)
    (hside : join (N.alg B) (N.alg (A ∩ Short.outside w)) = N.alg (leftover w g))
    (hrest : (spatialGain Ω).test (N.alg (A ∩ Short.outside w)))
    (hbase : join (N.alg (opposite g)) (N.alg (leftover w g)) = (Aperture.piece N w 0).commutant)
    (hrev : join (N.alg (opposite (g+f))) (N.alg (leftover w g)) = (Aperture.piece N w f).commutant)
    (hfin : chargeAt Ω (Aperture.piece N w f) (Aperture.piece N w 0) (N.alg (leftover w g)) ≠ ⊤)
    (hc : Cyclic (N.alg (A ∩ Short.outside w)) Ω)
    (hcyclic : Cyclic (N.alg (opposite g)) Ω) :
    Sliced N Ω w g f A A' B := by
  have hsub : N.alg (A ∩ Short.outside w) ≤ N.alg (leftover w g) :=
    N.mono (inter_subset_inter h.upper Subset.rfl)
  have hsep := (Aperture.disjoint hh (Small.zero hg.pos) g).mono le_rfl hsub
  have h₀ : PulseWord.Algebra.cap (N.alg A).commutant (N.alg (A ∩ Short.outside w)) =
      Aperture.piece N w 0 := by
    rw [PulseWord.Algebra.cap,← ho,join_assoc,hside,
      hbase,VonNeumannAlgebra.commutant_commutant]
  have h₁ : PulseWord.Algebra.cap (N.alg A').commutant (N.alg (A ∩ Short.outside w)) =
      Aperture.piece N w f := by
    rw [PulseWord.Algebra.cap,← hn,join_assoc,hside,
      hrev,VonNeumannAlgebra.commutant_commutant]
  have hx : N.alg (A ∩ Short.outside w) ≤ N.alg A' := by
    rw [h.changed]
    exact N.mono (subset_inter inter_subset_left
      ((inter_subset_inter h.upper Subset.rfl).trans (hg.retain hf)))
  refine ⟨he,?_,hsep,?_,?_,hrest,hside⟩
  · have hsm : N.alg A' ≤ N.alg A := by rw [h.changed]; exact N.mono inter_subset_left
    have hcy := Cyclic.mono hcyclic
      ((le_join_left _ _).trans_eq ho)
    exact split_new v hr he hsep hsm hcy hc hrest h₀ h₁
      (ne_top_of_le_ne_top hfin (chargeAt_mono _ _ _ hsub)) hx
  · rw [← h₀]
    exact closed_cap (anti (N.mono inter_subset_left))
  rw [← h₁]
  exact closed_cap (anti hx)


private theorem prepare {S : System H} {Ω : H}
    (h : Window d g f A A' B) (D : CutData S)
    (v : Vacuum Ω) (hr : (spatialGain Ω).Represents Ω)
    (hh : HorizontalRemoval S.net) (hrig : Sweep.PlanarRigid Ω (planeNet S.net))
    (hp : Propagates S.net) (hct : ∀ {V : Set Point}, IsOpen V → ∀ σ : Slice,
      σ.StableOn V → Nonempty (CompactTests S.net V))
    (hcy : ∀ U : Set Point, IsOpen U → U.Nonempty → Cyclic (S.net.alg U) Ω)
    (hA : Slice.Enclosed A)
    (hw : w ∈ Ioo d (2*d)) (hW : W ∈ Ioo (64*d) (128*d))
    (hbox : S.net.alg (develop (Short.box w)) = Aperture.piece S.net w 0)
    (hcore : ClosedOver (S.net.alg (develop (Short.box W \ closure (Short.box w))))
      (Aperture.piece S.net w 0))
    (hfee : chargeAt Ω (S.net.alg (opposite g)) (S.net.alg (develop (Short.box W))).commutant
      (Aperture.piece S.net w 0) ≠ ⊤)
    (hj : join (S.net.alg A) (S.net.alg B) = S.net.cut g) :
    join (Aperture.piece S.net w 0) (S.net.alg (A ∩ Short.outside w)) = S.net.alg A ∧
    join (S.net.alg B) (S.net.alg (A ∩ Short.outside w)) = S.net.alg (leftover w g) ∧
    (spatialGain Ω).test (S.net.alg (A ∩ Short.outside w)) ∧
    Cyclic (S.net.alg (A ∩ Short.outside w)) Ω := by
  obtain ⟨σ,hσ,hk⟩ := h.attach hA hw
  have hk' : plane '' frontier (Short.box w) ⊆ σ.graph :=
    (image_mono frontier_subset_closure).trans hk
  have hu : IsOpen (Short.box w) := open_rectangle _ _ _
  have hc := hcy _ (isOpen_develop ((open_rectangle _ _ _).sdiff isClosed_closure))
    (h.core_nonempty hw hW)
  have hq := hcy _ (isOpen_develop hu) (h.box_nonempty hw)
  have htest := h.hole_test hw D.locality hcy
    (hct (isOpen_develop hu) σ (Slice.stable_develop hu hk')).some
  rw [hbox] at hq htest
  have hrest := h.rest_test hw D.locality hcy
    (hct (h.initial.inter (outside_open _)) σ (hσ.inter (Slice.stable_outside hk'))).some
  have hi := h.split_outer hw hW hbox hh hrig
  have he := h.split_old hw hbox hσ hk hh hrig hp
  have hside : join (S.net.alg B) (S.net.alg (A ∩ Short.outside w)) = S.net.alg (leftover w g) :=
    h.side_join D v hr hh hrig hp hw hW hcore hfee hc hq htest hi he hj
  exact ⟨he,hside,hrest,hc.mono (S.net.mono (h.core_le hw hW))⟩

theorem sliced (h : Window d g f A A' B) (K : Kinematics G) (D : CutData K.system)
    (v : Vacuum G.vacuum) (hr : (spatialGain G.vacuum).Represents G.vacuum)
    (hh : HorizontalRemoval G.net) (hrig : Sweep.PlanarRigid G.vacuum (planeNet G.net))
    (hp : Propagates G.net) (hct : ∀ {V : Set Point}, IsOpen V → ∀ σ : Slice,
      σ.StableOn V → Nonempty (CompactTests G.net V))
    (hs : TypeI.LocalSplit (planeNet G.net)) (ht : TypeI.ThickDual (planeNet G.net))
    (ha : AffinePrices G) (hA : Slice.Enclosed A)
    (hw : w ∈ Ioo d (2*d)) (hW : W ∈ Ioo (64*d) (128*d))
    (hbox : G.net.alg (develop (Short.box w)) = Aperture.piece G.net w 0)
    (hcore : ClosedOver (G.net.alg (develop (Short.box W \ closure (Short.box w))))
      (Aperture.piece G.net w 0))
    (hfee : chargeAt G.vacuum (G.net.alg (opposite g)) (G.net.alg (develop (Short.box W))).commutant
      (Aperture.piece G.net w 0) ≠ ⊤)
    (ho : join (G.net.alg (opposite g)) (G.net.alg B) = (G.net.alg A).commutant)
    (hn : join (G.net.alg (opposite (g+f))) (G.net.alg B) = (G.net.alg A').commutant)
    (hj : join (G.net.alg A) (G.net.alg B) = G.net.cut g)
    (_hb : Apart (G.net.alg A) (G.net.alg B)) :
    Sliced G.net G.vacuum w g f A A' B := by
  obtain ⟨hg,hf⟩ := h.shrink hw
  obtain ⟨he,hside,hrest,hct'⟩ := h.prepare D v hr hh hrig hp hct G.cyclic hA hw hW hbox hcore hfee hj
  obtain ⟨z⟩ := ha hg hf
  have hle : Aperture.piece G.net w f ≤ Aperture.piece G.net w 0 :=
    cap_anti (Pressure.oppositeCut_mono _ hf.nonneg) _
  have hfin := z.finite v hle
  rw [← z.eq v hle] at hfin
  exact h.assemble v hr hh hg hf ho hn he hside hrest
    (Aperture.affine_base_reverse K D hh hp hs ht hg)
    (Aperture.affine_reverse K D hh hp hs ht hg hf) hfin
    hct'
    (G.cyclic _ (isOpen_opposite _) (exterior_nonempty hg))

end UniqueCFT.Entropy.Pulse.Variation.Window
end
