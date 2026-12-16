module

public import UniqueCFT.Entropy.Contact.Regular
public import UniqueCFT.Lattice.ContactTransfer.Net

/-! Moving disks with two separated open probes. The outer observations
use strictly enlarged windows. The exceptional set of radii depends only
on the continuum vector and net. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.ContactTransfer

open Entropy Entropy.Sweep StripWindow PulseWord.Algebra
open QFTModel.Ising3D Filter MeasureTheory Metric Set
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}
    {r u v : ℝ} {L R : Set ℂ} {N s : ℕ → ℝ}

/-- Physical windows and their local trial criteria. The larger reading
needs only inner recovery, and only the smaller reading asks for outer
localization on strictly enlarged regions. -/
structure WindowTrials (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (N : ℕ → ℝ) : Prop where
  inner : ∀ ⦃r R s⦄, DiskProbe r R → Tendsto s atTop (𝓝 r) →
    ∀ᵐ ω ∂law, Recovers (diskPair R N s ω) Ω (M (ball 0 r)) (M R)
  outer : ∀ ⦃r R s t Q⦄, DiskProbe r R → Tendsto s atTop (𝓝 r) →
    r < t → closure R ⊆ Q → DiskProbe t Q →
    ∀ᵐ ω ∂law, Locates (diskPair R N s ω) Ω (M (ball 0 t)) (M Q)
  joint : ∀ ⦃r u v L R s⦄, 0 < r → 0 < u → 0 < v →
    ArmProbe r u v L R → IsOpen L → IsOpen R → Tendsto s atTop (𝓝 r) →
    ∀ᵐ ω ∂law, Recovers (testPair R (diskAndLeft L N s) N ω) Ω (M R)
      (join (M (ball 0 r)) (M L))

namespace WindowTrials

theorem finite (h : WindowTrials Ω M N) (ν : CriticalState)
    (hΩ : ‖Ω‖ = 1) (hN : Tendsto N atTop atTop) : DiskFinite Ω M := by
  intro r R hr
  obtain ⟨a,b,hb⟩ := hr.inside
  obtain ⟨C,hc⟩ := controlled_disk ν hr.window hb hr.pos (s := fun _ => r) tendsto_const_nhds hN
  obtain ⟨ω,hω⟩ := (h.inner hr (s := fun _ => r) tendsto_const_nhds).exists
  exact hω.integrable hΩ (hc ω)

theorem probe (h : WindowTrials Ω M N) (hf : DiskFinite Ω M)
    (hr : 0 < r) (hu : 0 < u) (hv : 0 < v)
    (ha : ArmProbe r u v L R) (hl : IsOpen L) (ho : IsOpen R)
    (he : RegularProbe Ω M r R) (hs : Tendsto s atTop (𝓝 r)) :
    ProbeTrials Ω (M R) (M (ball 0 r)) (join (M (ball 0 r)) (M L)) R (diskAndLeft L N s) N s := by
  have hd : DiskProbe r R := ⟨hr,ho,0,v,ha.right_inside⟩
  refine ⟨h.joint hr hu hv ha hl ho hs,h.inner hd hs,?_⟩
  intro y hy
  obtain ⟨t,Q,ht,hq,hp,hy'⟩ := he y hy
  exact ⟨_,_,hf hp,hy',h.outer hd hs ht hq hp⟩

/-- All positive arm lengths at a regular radius, simultaneously for
every sequence of radii tending to it. -/
theorem net (h : WindowTrials Ω M N) (hΩ : ‖Ω‖ = 1) (hf : DiskFinite Ω M)
    (hm : PlanarLocal M) (hc : CircleCover M r)
    (he : RegularRadius Ω M r) (hr : 0 < r) (hs : Tendsto s atTop (𝓝 r)) :
    NetTrials Ω M r N s := by
  intro u v hu hv
  have hol : IsOpen (leftArm r u) := (isOpen_tube _ _ _).sdiff isClosed_closedBall
  have hor : IsOpen (rightArm r v) := (isOpen_tube _ _ _).sdiff isClosed_closedBall
  have hbl := (window_openWing r (-u) 0).bounded
  have hbr := (window_openWing r 0 v).bounded
  obtain ⟨p,hp⟩ := exists_probe_exhaustion hol
  let L (i : ℕ) := probeBase (p i)
  obtain ⟨R,hR,hreg⟩ := he.exhaustion hΩ hm.isotone hf hr 0 v
  have hL (i : ℕ) : Window (L i) :=
    ⟨(hp.open_set i).measurableSet,hbl.subset (hp.subset i)⟩
  have hR' (j : ℕ) : Window (R j) :=
    ⟨(hR.open_set j).measurableSet,hbr.subset (hR.subset j)⟩
  have hd : Disjoint (ball 0 r) (leftArm r u) :=
    Set.disjoint_left.mpr fun _ hz hz' => hz'.2 (ball_subset_closedBall hz)
  have hd' : Disjoint (ball 0 r) (rightArm r v) :=
    Set.disjoint_left.mpr fun _ hz hz' => hz'.2 (ball_subset_closedBall hz)
  exact ⟨{
    disk := hm.matrix _ isOpen_ball isBounded_ball
    full := hm.matrix _ hor hbr
    left := fun i => M (L i)
    right := fun j => M (R j)
    left_matrix := fun i => hm.matrix _ (hp.open_set i) (hL i).bounded
    right_matrix := fun j => hm.matrix _ (hR.open_set j) (hR' j).bounded
    left_le := fun i => hm.isotone (hp.subset i)
    right_le := fun j => hm.isotone (hR.subset j)
    left_inner := hp.adjoin hm.isotone hc hol hbl _ _
    right_inner := hR.adjoin hm.isotone hc hor hbr _ _
    disk_left := hm.locality hd
    apart := (hm.locality hd').join_left (hm.locality (left_right_disjoint _ hu.le hv.le))
    probes := fun i j => by
      have ha : ArmProbe r u v (L i) (R j) := ⟨hL i,hR' j,hp.inside i,hR.inside j⟩
      exact ⟨_,_,ha,h.probe hf hr hu hv ha (hp.open_set i) (hR.open_set j) (hreg j) hs⟩ }⟩

theorem countable_exception (h : WindowTrials Ω M N) (ν : CriticalState)
    (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M)
    (hc : ∀ r : ℝ, 0 < r → CircleCover M r) (hN : Tendsto N atTop atTop) :
    {r : ℝ | 0 < r ∧ ¬ ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝 r) → NetTrials Ω M r N s}.Countable := by
  have hf := h.finite ν hΩ hN
  apply (hf.countable_exception hΩ hm.isotone).mono
  rintro r ⟨hr,hn⟩ he
  exact hn fun _ hs => h.net hΩ hf hm (hc r hr) he hr hs

end WindowTrials
end UniqueCFT.ContactTransfer
end
