module

public import UniqueCFT.Conformal.Pressure.ThinRejoin
public import UniqueCFT.Conformal.Pressure.ThinCover
public import UniqueCFT.Conformal.Pressure.Budget.Rectangle
import Mathlib.Tactic.Linarith

/-! Actual simultaneous removals on the two sides of the fixed frame.
The right algebra is the development remaining outside the box. Its
matrix approximation uses precisely the same spacelike section as the
two joins. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short Set Filter
open PulseWord.Algebra UniqueCFT.Modular.Inclusion
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {K : Kinematics G} {w δ t : ℝ} {ht : 0 < t}
    {f g b k : Profile}

/-- The region inclusion, which can be intersected with either side
of the fixed box before forming any operator algebra. -/
theorem thinRegion_subset (hf : Roof f) (hg : ∀ x, 2*g x ≤ f x) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ ht : 0 < t, thinRegion ht f ⊆ region g := by
  obtain ⟨L,_,hs⟩ := hf.slope
  have hu : Tendsto (fun t : ℝ => (t/2 * L)^2) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => (t/2*L)^2) := by fun_prop
    simpa using hc.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0) |>.tendsto
  filter_upwards [hu.eventually_lt_const one_pos] with t hl
  intro ht
  apply Subset.trans _ (tilt_inside ht 0 g)
  apply image_mono
  apply develop_mono
  intro z hz
  have h₁ : t • g ≤ (t/2) • f := by
    intro x
    change t * g x ≤ (t/2) * f x
    linarith only [mul_le_mul_of_nonneg_left (hg x) ht.le]
  have h := region_anti h₁ (roof_above_plane hf hs ht hl.le hz)
  have he : boost t⁻¹ = tilt ht 0 := by
    funext p
    simp [boost,tilt_apply,div_eq_mul_inv,mul_comm]
  have he' := boost_region (inv_pos.mpr ht) (t • g)
  rw [inv_smul_smul₀ ht.ne',he] at he'
  change tilt ht 0 (plane z) ∈ region g
  rw [← he']
  exact mem_image_of_mem _ h

namespace ThinPlane

variable [TopologicalSpace.SeparableSpace H] (p : ThinPlane G)

include p

theorem removed (D : CutData K.system)
    (hh : HorizontalRemoval G.net) (hr : Sweep.PlanarRigid G.vacuum (planeNet G.net))
    (hp : Propagates G.net)
    (hct : ∀ {V : Set Point}, IsOpen V → ∀ σ : Slice,
      (∀ x ∈ V, ∀ y ∈ σ.graph, ¬spacelike x y → y ∈ V) → Nonempty (CompactTests G.net V))
    (hw : 0 < w) (a : Anchor (-w) w w δ b k)
    (hb : Roof b) (hk : Roof k) (hf : ∀ x, 2*f x ≤ b x) (hg : ∀ x, 2*g x ≤ k x) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ ht : 0 < t,
      Nonempty (RemovedPair G.vacuum (Aperture.piece G.net w f) (Aperture.piece G.net w 0)
        (G.net.alg (leftover w g)) (G.net.alg (leftover w 0)) (G.net.cut 0).commutant
        (thinOpening G.net ht b) (thinOpening G.net ht k)) := by
  let F := fun x => max (b x) (k x)
  have hF : Roof F := hb.join hk
  have hf' : ∀ x, 2*f x ≤ F x := fun _ => (hf _).trans (le_max_left _ _)
  have hg' : ∀ x, 2*g x ≤ F x := fun _ => (hg _).trans (le_max_right _ _)
  filter_upwards [p.pair_dual D hb hk,thinRegion_subset hF hf',thinRegion_subset hF hg',
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)] with t hd hu hv ht'
  intro ht
  obtain ⟨σ,hσ⟩ := thin_rim a ht ht'
  let V := thinRegion ht F
  let R := G.net.alg (thinRest ht w F)
  let L := G.net.alg (V ∩ develop (Geometry.Pulse.Short.box w))
  have he : join L R = cap (join (G.net.cut 0).commutant (thinOpening G.net ht b))
      (thinOpening G.net ht k) :=
    (Aperture.across_eq hh hr hp hw (thinRegion_open ht hF) (thinRegion_wedge ht hF)
      hσ.box (hσ.stable hF)).trans (hd ht).symm
  have ha : Apart (G.net.cut 0).commutant (thinOpening G.net ht k) := anti (p.opening_le K ht hk)
  have hbk : ∀ x, 0 < b x → 0 < k x → False := by
    intro x hx hy
    obtain ⟨hl,hr⟩ := a.inner x hx
    rcases a.outer x hy with h | h
    · linarith only [hl,h,a.pos]
    · linarith only [hr,h,a.pos]
  refine ⟨L,R,?_,?_,p.rejoin_outside K hp a ht' hb hk hσ,he,?_,?_,
    ha.join_left (p.opening_apart K ht hb hk hbk),?_,p.test K ht hk⟩
  · exact (G.net.mono (inter_subset_inter (hu ht) Subset.rfl)).trans (Aperture.inner G.locality w f)
  · exact G.net.mono (inter_subset_inter (hv ht) Subset.rfl)
  · have h₀ := Pressure.Budget.join_rest K D hh hr hp (Small.zero hw)
    change join (Aperture.piece G.net w 0) (G.net.alg (leftover w 0)) = _ at h₀
    rw [h₀,Apart,VonNeumannAlgebra.commutant_commutant]
  · exact (cap_apart _ _).mono ((le_join_right L R).trans_eq he) le_rfl
  · exact RailTests.approx (hct (thinRest_open ht w hF) σ (hσ.rest hF))

end ThinPlane
end UniqueCFT.Entropy.Pulse
end
