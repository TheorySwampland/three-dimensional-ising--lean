module

public import UniqueCFT.Entropy.Pulse.NotchMotion
public import UniqueCFT.Entropy.Isolated.Test

/-! A concrete opening obtained from a rectangular planar patch.
No cost on the long tube and no approximation of an arbitrary bounded
spacetime region are required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Capped

open UniqueCFT.Geometry Geometry.Pulse Geometry.Wedge PulseWord PulseWord.Algebra Set Sweep
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : Wedge.System H} {Ω : H} {a L β : ℝ} {i j : Rails a L}
    {w : NotchInterval i j β} {s : NotchScale w}

/-- Common inputs to all opening comparisons in this net. -/
structure PlaneData (S : Wedge.System H) (Ω : H) : Prop where
  vacuum : S.modular.vacuum = Ω
  unit : ‖Ω‖ = 1
  cyclic : ∀ U : Set Point, IsOpen U → U.Nonempty → Cyclic (S.net.alg U) Ω
  planar : PlanarLocal (planeNet S.net)
  circle : ∃ r, CircleCover (planeNet S.net) r
  rigid : PlanarRigid Ω (planeNet S.net)
  horizontal : HorizontalRemoval S.net
  boosts : Short.Boosts Ω S.net
  propagate : Propagates S.net
  cost : IsolatedCost Ω (planeNet S.net)
  reflected : ReflectedCost S.net Ω

namespace PlaneData

variable (p : PlaneData S Ω) (D : CutData S) (o : NotchBox s)
    (u : TiltMotion S.net Ω s.positive w.c)

include p

theorem cyclic_window (A : Set ℂ) (ho : IsOpen A) (hn : A.Nonempty) :
    Cyclic (planeNet S.net A) Ω := by
  rw [planeNet_open _ ho]
  obtain ⟨z,hz⟩ := hn
  exact p.cyclic _ (isOpen_develop ho)
    ⟨plane z,show z ∈ plane ⁻¹' develop A by rwa [plane_develop]⟩

include D u

theorem tilted_cost :
    chargeAt Ω (S.net.alg i.upper)
      (S.net.alg (tilt s.positive w.c '' develop o.window)).commutant
      (S.net.alg (tilt s.positive w.c '' develop o.opening)) ≠ ⊤ := by
  refine ReflectedCost.finite p.reflected (g := i.g) (c := w.c) p.unit i.g_cont i.bounded_g ?_
    (anti (S.net.mono (image_mono (develop_mono o.inside)))) ?_
  · exact (D.locality.opposite_le _).trans (anti (S.net.mono o.reflected_inside))
  have hc := chargeAt_conjugate u.u p.unit (planeNet S.net (above 0)).commutant
    (planeNet S.net o.window).commutant (planeNet S.net o.opening)
  rw [u.fixed,TiltMotion.opposite D u,← conjugate_commutant,
    u.window o.window_open,u.window o.opening_open] at hc
  rw [hc]
  exact planar_cost S p.unit p.vacuum p.cost o

variable [TopologicalSpace.SeparableSpace H]

theorem local_patch (hi : i.Guarded)
    (hd : (planeNet S.net o.core).commutant ≤ planeNet S.net (closure o.core)ᶜ) :
    LocalPatch S.net Ω (o.realize hi) := by
  refine ⟨?_,?_,?_,?_,p.tilted_cost D o u⟩
  · have ht := conjugate_mono u.u (planar_split o p.horizontal p.rigid)
    rw [conjugate_join,u.window o.window_open,u.window o.core_open,
      u.window o.opening_open] at ht
    rw [alg_union _ (o.realize hi).core_open (o.realize hi).hole_open]
    exact ht
  · intro x hx
    obtain ⟨hc,he⟩ := o.collar_center hx
    rw [← he]
    exact u.remove p.horizontal o.collar_open (i.open_upper.union (o.realize hi).hole_open)
      (fun _ hz hn => o.collar_split hz hn) hc
  · obtain ⟨ha,he⟩ := planar_rejoin o D.locality p.horizontal hd
    have ht := ha.conjugate u.u
    have hv := congrArg (conjugate u.u) he
    rw [conjugate_join,← conjugate_commutant,u.window o.core_open,
      u.window o.opening_open] at hv
    rw [u.window o.opening_open] at ht
    exact ⟨_,ht,hv⟩
  · obtain ⟨_,hc⟩ := p.circle
    have ht := spatial_test_conjugate u.u (p.planar.spatial_test hc p.cyclic_window
      o.opening_open o.opening_bounded)
    rw [u.fixed,u.window o.opening_open] at ht
    exact ht

omit u in
theorem opening (hi : i.Guarded)
    (hd : (planeNet S.net o.core).commutant ≤ planeNet S.net (closure o.core)ᶜ) :
    Nonempty (Notch S.net Ω i j true) := by
  obtain ⟨v⟩ := tilt_motion S p.vacuum p.boosts s.positive w.c
  exact ⟨(p.local_patch D o v hi hd).notch p.propagate⟩

end PlaneData
end UniqueCFT.Entropy.Pulse.Capped
end
