module

public import UniqueCFT.Entropy.Contact.Region
public import UniqueCFT.Entropy.Partition.Sample
public import UniqueCFT.Entropy.TubeCost
public import UniqueCFT.Entropy.SweepExterior
import Mathlib.Tactic.Ring

/-! Test both arms from the interior, while keeping the full disk as the
conditioning region in every lattice sample. The two finite mutual
information readings share both the lattice and the right-hand probe. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open MeasureTheory Metric Filter Set Partition
open scoped Topology
variable {S : Finset Site → ℝ} {L R : Set ℂ} {r u v N : ℝ}

/-- Interior probe windows, with positive room to vary the disk radius. -/
structure ArmProbe (r u v : ℝ) (L R : Set ℂ) : Prop where
  left : Window L
  right : Window R
  left_inside : closure L ⊆ leftArm r u
  right_inside : closure R ⊆ rightArm r v

/-- The actual contact information on a single lattice, before averaging. -/
def sampleContact (S : Finset Site → ℝ) (r u v : ℝ) (ω : Circle × ℂ) : ℝ :=
  cmi S (sites ω (wing r (-u) 0)) (sites ω (ball 0 r)) (sites ω (wing r 0 v))

/-- Information of the right test with the entire disk and the left test. -/
def probeJoint (S : Finset Site → ℝ) (N r : ℝ) (L R : Set ℂ) (ω : Circle × ℂ) : ℝ :=
  sampleInfo S (magnify N R) (ball 0 (N*r) ∪ magnify N L) ω

/-- Information of the identical right test with just the entire disk. -/
def probeDisk (S : Finset Site → ℝ) (N r : ℝ) (R : Set ℂ) (ω : Circle × ℂ) : ℝ :=
  sampleInfo S (magnify N R) (ball 0 (N*r)) ω

theorem sampleContact_nonneg (h : Submodular S) (r : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ω : Circle × ℂ) : 0 ≤ sampleContact S r u v ω :=
  h.cmi_nonneg_of_disjoint (sites_disjoint (window_wing _ _ _) (window_wing _ _ _)
    (wing_disjoint r hu hv) ω)

theorem sampleContact_integrable (S : Finset Site → ℝ) (r u v : ℝ) :
    Integrable (sampleContact S r u v) law := by
  have hl := window_wing r (-u) 0
  have hd := window_ball 0 r
  have hr := window_wing r 0 v
  have h₁ := integrable_sites S (hl.union hd)
  have h₂ := integrable_sites S (hd.union hr)
  have h₃ := integrable_sites S hd
  have h₄ := integrable_sites S ((hl.union hd).union hr)
  have h' := ((h₁.add h₂).sub h₃).sub h₄
  simpa only [Pi.add_def,Pi.sub_def,sites_union (hl.union hd).bounded hr.bounded,
    sites_union hl.bounded hd.bounded,sites_union hd.bounded hr.bounded] using! h'

theorem contact_eq_integral (S : Finset Site → ℝ) (r u v : ℝ) :
    contact S r u v = ∫ ω, sampleContact S r u v ω ∂law := by
  simp only [contact,sampleContact,wing,tube_singleton,Complex.ofReal_zero]

theorem probe_difference (S : Finset Site → ℝ) (hN : 0 < N) (hL : Window L)
    (R : Set ℂ) (r : ℝ) (ω : Circle × ℂ) :
    probeJoint S N r L R ω - probeDisk S N r R ω =
      cmi S (sites ω (magnify N L)) (sites ω (ball 0 (N*r))) (sites ω (magnify N R)) := by
  rw [probeJoint,probeDisk,sampleInfo,sampleInfo,
    sites_union isBounded_ball (hL.magnify hN).bounded,
    cmi_chain,Finset.empty_union,add_sub_cancel_left,cmi_symm]

/-- The lattice inequality is uniform in orientation and displacement.
The buffer used by the probes does not occur in the disk term. -/
theorem ArmProbe.eventually_le (ha : ArmProbe r u v L R) (h : Submodular S)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    {ι : Type*} {l : Filter ι} {s T : ι → ℝ}
    (hs : Tendsto s l (𝓝 r)) (hT : ∀ᶠ i in l, 0 < T i) :
    ∀ᶠ i in l, ∀ ω, probeJoint S (T i) (s i) L R ω - probeDisk S (T i) (s i) R ω ≤
      sampleContact S (T i*s i) (T i*u) (T i*v) ω := by
  have hl := eventually_magnify_subset_wing ha.left ha.left_inside hs hT
  have hr := eventually_magnify_subset_wing ha.right ha.right_inside hs hT
  filter_upwards [hl,hr,hT] with i hl hr hi
  simp only [mul_neg,mul_zero] at hl hr
  intro ω
  rw [probe_difference S hi ha.left]
  have h₁ := window_wing (T i*s i) (-(T i*u)) 0
  have h₂ := window_wing (T i*s i) 0 (T i*v)
  exact h.cmi_mono (sites_mono h₁.bounded hl ω) (sites_mono h₂.bounded hr ω)
    (sites_disjoint h₁ h₂ (wing_disjoint _ (mul_nonneg hi.le hu) (mul_nonneg hi.le hv)) ω)

end UniqueCFT.Entropy.Sweep
end
