module

public import UniqueCFT.Conformal.Pressure.ThinChoice
public import UniqueCFT.Entropy.WordMotion

/-!
# Physical openings on tilted planes

For a fixed compact piecewise affine roof, the relative commutant is
the algebra of its upper complement for every sufficiently large
boost. The same transformation acts on both sides of the opening.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse PulseWord.Algebra Set Filter
open UniqueCFT.Modular.Inclusion Notch Sweep
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {K : Kinematics G} {f g : Profile} {t : ℝ} {N : Net H}

structure ThinPlane (G : Ground H) : Prop where
  unit : ‖G.vacuum‖ = 1
  planar : PlanarLocal (planeNet G.net)
  seam : Removable (planeNet G.net)
  outer : Outer (planeNet G.net)
  control : ThinRange G.vacuum (planeNet G.net)

theorem ThinPlane.of_control (hu : ‖G.vacuum‖ = 1) (hp : PlanarLocal (planeNet G.net))
    (hs : Removable (planeNet G.net)) (ho : Outer (planeNet G.net))
    (hc : ThinControl G.vacuum (planeNet G.net)) : ThinPlane G :=
  ⟨hu,hp,hs,ho,hc.range⟩

def thinOpening (N : Net H) (ht : 0 < t) (f : Profile) :=
  chartNet N (tilt ht 0) (opening (t • f))

def thinAbove (N : Net H) (ht : 0 < t) (f : Profile) :=
  chartNet N (tilt ht 0) (Notch.upper (t • f) 0)

theorem roof_scale (hf : Roof f) (ht : 0 < t) : Roof (t • f) := by
  have h : t • f = placedRoof t 0 f := by funext x; simp [placedRoof]
  rw [h]
  exact roof_placed hf ht _

theorem thin_chart (K : Kinematics G) (ht : 0 < t) {W : Set ℂ} (ho : IsOpen W) :
    conjugate (ThinFrame.motion K 0 t) (planeNet G.net W) =
      chartNet G.net (tilt ht 0) W := by
  simpa using ThinFrame.window K 0 ht ho

theorem thin_left (K : Kinematics G) (ht : 0 < t) (hf : Roof f) (x : ℝ) :
    conjugate (ThinFrame.motion K x t) (planeNet G.net (opening (placedRoof t x f))) =
      thinOpening G.net ht f := by
  rw [← exposed_placed]
  exact ThinFrame.window K x ht (opening_open (roof_scale hf ht))

theorem thin_right (K : Kinematics G) (ht : 0 < t) (hf : Roof f) (x : ℝ) :
    conjugate (ThinFrame.motion K x t) (planeNet G.net (Notch.upper (placedRoof t x f) 0)) =
      thinAbove G.net ht f := by
  rw [← upper_placed]
  exact ThinFrame.window K x ht (upper_open (roof_scale hf ht) 0)

namespace ThinPlane

variable (p : ThinPlane G)

include p in
theorem opening_le (K : Kinematics G) (ht : 0 < t) (hf : Roof f) :
    thinOpening G.net ht f ≤ G.net.cut 0 := by
  have he := p.planar.isotone
    (show opening (t • f) ⊆ above 0 from inter_subset_left)
  rw [planeNet_above_zero] at he
  have hu := conjugate_mono (ThinFrame.motion K 0 t) he
  rwa [thin_chart K ht (opening_open (roof_scale hf ht)),ThinFrame.base K _ ht] at hu

include p in
theorem rejoin (K : Kinematics G) (ht : 0 < t) (hf : Roof f) :
    join (thinAbove G.net ht f) (thinOpening G.net ht f) = G.net.cut 0 := by
  have hr := roof_scale hf ht
  have hi := upper_half hr
  have h := Notch.Removable.split p.seam hr (open_above _) Subset.rfl
  rw [inter_eq_self_of_subset_right hi] at h
  have he := le_antisymm (join_le.mpr ⟨p.planar.isotone hi,
    p.planar.isotone (show opening (t • f) ⊆ above 0 from inter_subset_left)⟩) h
  rw [planeNet_above_zero] at he
  have hu := congrArg (conjugate (ThinFrame.motion K 0 t)) he
  rwa [conjugate_join,thin_chart K ht (upper_open hr _),thin_chart K ht (opening_open hr),
    ThinFrame.base K _ ht] at hu

variable [TopologicalSpace.SeparableSpace H]

include p in
theorem dual (D : CutData K.system) (hf : Roof f) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ ht : 0 < t,
      cap (G.net.cut 0).commutant (thinOpening G.net ht f) = thinAbove G.net ht f := by
  obtain ⟨x,O,hc⟩ := p.control.choice p.planar.isotone hf
  filter_upwards [hc] with t h
  intro ht
  have he := h.dual D.covariant p.unit p.planar p.seam p.outer (roof_placed hf ht x)
  have hu := congrArg (conjugate (ThinFrame.motion K x t)) he
  rwa [PulseWord.Algebra.cap,← conjugate_commutant,conjugate_join,← conjugate_commutant,
    ThinFrame.base K x ht,thin_left K ht hf,thin_right K ht hf] at hu

include p in
theorem test (K : Kinematics G) (ht : 0 < t) (hf : Roof f) :
    (spatialGain G.vacuum).test (thinOpening G.net ht f) := by
  have hr := roof_scale hf ht
  have hx : (spatialGain G.vacuum).test (planeNet G.net (opening (t • f))) := by
    by_cases hn : (opening (t • f)).Nonempty
    · exact opening_test G p.planar hr hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn,planeNet_open _ isOpen_empty]
    have he : develop ∅ = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun q hq => hq (foot_mem q)
    have h := (compactTests_develop p.planar isOpen_empty).some
    rw [he] at h ⊢
    exact h.empty _
  have hu := spatial_test_conjugate (ThinFrame.motion K 0 t) hx
  rwa [ThinFrame.fixed,thin_chart K ht (opening_open hr)] at hu

end ThinPlane
end UniqueCFT.Entropy.Pulse
end
