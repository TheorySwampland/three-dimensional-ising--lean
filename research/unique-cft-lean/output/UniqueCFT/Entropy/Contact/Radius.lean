module

public import UniqueCFT.Entropy.Contact.Basis

/-! A single countable exceptional set of disk radii. For each member of
the countable probe family and each rational enlargement, take the
discontinuities of the monotone disk reading on its open domain. No
exception depends on an arm length or an approximating sequence. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open PulseWord.Algebra MeasureTheory Filter Metric Set
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {r s : ℝ} {P Q : Set ℂ}

/-- Test on the outside of an entire disk, strictly inside some finite
horizontal sweep. The two endpoints may depend on the test. -/
structure DiskProbe (r : ℝ) (P : Set ℂ) : Prop where
  pos : 0 < r
  open_set : IsOpen P
  inside : ∃ a b, closure P ⊆ openWing r a b

theorem DiskProbe.window (h : DiskProbe r P) : Window P := by
  obtain ⟨a,b,hi⟩ := h.inside
  exact ⟨h.open_set.measurableSet,
    (window_openWing r a b).bounded.subset (subset_closure.trans hi)⟩

theorem DiskProbe.eventually (h : DiskProbe r P) : ∀ᶠ t in 𝓝 r, DiskProbe t P := by
  obtain ⟨a,b,hi⟩ := h.inside
  have hc : Window (closure P) := ⟨isClosed_closure.measurableSet,h.window.bounded.closure⟩
  have h' : closure (closure P) ⊆ openWing r a b := by rwa [closure_closure]
  filter_upwards [eventually_gt_nhds h.pos,eventually_subset_openWing hc h'] with t ht ht'
  exact ⟨ht,h.open_set,a,b,ht'⟩

def diskReading (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (r : ℝ) (P : Set ℂ) : ℝ :=
  mutualInfo Ω (M (ball 0 r)) (M P)

/-- Integrability of separated disk readings. In the lattice application
this is obtained from the uniform product estimate and interior words. -/
def DiskFinite (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) : Prop :=
  ∀ ⦃r P⦄, DiskProbe r P → FiniteInfo Ω (M (ball 0 r)) (M P)

theorem DiskFinite.mono (h : DiskFinite Ω M) (hΩ : ‖Ω‖ = 1) (hm : Monotone M)
    (hq : DiskProbe s Q) (hrs : r ≤ s) (hpq : P ⊆ Q) :
    diskReading Ω M r P ≤ diskReading Ω M s Q := by
  have hd := hm (ball_subset_ball (x := (0 : ℂ)) hrs)
  have hp := hm hpq
  apply setIntegral_mono_on ((h hq).mono hΩ hd hp) (h hq) measurableSet_Ioi
  exact fun _ ht => sub_le_sub (resolvent_mono hΩ hd hp ht) le_rfl

/-- A radius regular on every member of a fixed countable family. -/
def RegularRadius (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (r : ℝ) : Prop :=
  ∀ (p : ProbeIndex) (q : ℚ), DiskProbe r (thickening (q : ℝ) (probeBase p)) →
    ContinuousAt (fun t => diskReading Ω M t (thickening (q : ℝ) (probeBase p))) r

theorem DiskFinite.countable_exception (h : DiskFinite Ω M) (hΩ : ‖Ω‖ = 1)
    (hm : Monotone M) : {r | ¬ RegularRadius Ω M r}.Countable := by
  let jump (P : Set ℂ) := {t | DiskProbe t P ∧
    ¬ ContinuousWithinAt (fun s => diskReading Ω M s P) {s | DiskProbe s P} t}
  have hc (P : Set ℂ) : (jump P).Countable := by
    have hmono : MonotoneOn (fun s => diskReading Ω M s P) {s | DiskProbe s P} :=
      fun _ _ _ ht hst => h.mono hΩ hm ht hst Subset.rfl
    exact hmono.countable_not_continuousWithinAt
  refine (countable_iUnion fun p : ProbeIndex => countable_iUnion fun q : ℚ =>
    hc (thickening (q : ℝ) (probeBase p))).mono ?_
  intro t ht
  by_contra hn
  apply ht
  intro p q hp
  apply ContinuousWithinAt.continuousAt _ hp.eventually
  exact Classical.byContradiction fun h' => hn (mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨q,hp,h'⟩⟩)

theorem DiskFinite.ae_regular (h : DiskFinite Ω M) (hΩ : ‖Ω‖ = 1) (hm : Monotone M) :
    ∀ᵐ r, RegularRadius Ω M r :=
  ae_iff.mpr ((h.countable_exception hΩ hm).measure_zero volume)

/-- An upper comparison needs arbitrarily accurate bounds on a larger
disk paired with a slightly larger open set. -/
def RegularProbe (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (r : ℝ) (P : Set ℂ) : Prop :=
  ∀ y : ℝ, diskReading Ω M r P < y → ∃ (s : ℝ) (Q : Set ℂ),
    r < s ∧ closure P ⊆ Q ∧ DiskProbe s Q ∧ diskReading Ω M s Q < y

end UniqueCFT.Entropy.Sweep
end
