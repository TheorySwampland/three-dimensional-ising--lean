module

public import UniqueCFT.Entropy.Contact.Exhaust
public import UniqueCFT.Entropy.Contact.Limit
public import UniqueCFT.Lattice.ContactTransfer.Test
public import UniqueCFT.Lattice.Strip.Entropy

/-! From separated two-window trials to the full conditional information
of two touching arms. The smaller reading is tested on the entire disk.
Only this term needs weak localization and product domination. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.ContactTransfer

open Entropy Entropy.Sweep Entropy.Partition StripWindow PulseWord.Algebra
open QFTModel.Ising3D Filter MeasureTheory Metric Set
open scoped Topology ENNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {A B D X Y : VonNeumannAlgebra H}
    {r u v y : ℝ} {L R : Set ℂ} {s N : ℕ → ℝ}

/-- The entire conditioning disk and a fixed left probe, in lattice units. -/
def diskAndLeft (L : Set ℂ) (N s : ℕ → ℝ) (n : ℕ) : Set ℂ :=
  ball 0 (N n*s n) ∪ magnify (N n) L

theorem ProbeTrials.matrix_le_contact (ν : CriticalState) (hΩ : ‖Ω‖ = 1)
    (ha : ArmProbe r u v L R) (hr : 0 < r) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : Tendsto s atTop (𝓝 r)) (hN : Tendsto N atTop atTop)
    (ht : ProbeTrials Ω A D (join D B) R (diskAndLeft L N s) N s)
    (hd : Apart (join D B) A) (hx : Factor X) (hx' : X ≤ A)
    (hy : y < mutualInfo Ω X (join D B) - mutualInfo Ω A D) :
    ∀ᶠ n in atTop, y < scaledContact (planeEntropy ν) N s u v n := by
  let F := fun n => sampleContact (planeEntropy ν) (N n*s n) (N n*u) (N n*v)
  have hn : ∀ᶠ n in atTop, ∀ ω, 0 ≤ F n ω := by
    filter_upwards [hN.eventually (eventually_ge_atTop 0)] with n hn
    exact sampleContact_nonneg (planeEntropy_submodular ν) _ (mul_nonneg hn hu) (mul_nonneg hn hv)
  have he := ha.eventually_le (planeEntropy_submodular ν) hu hv hs
    (hN.eventually (eventually_gt_atTop 0))
  have hle : ∀ᶠ n in atTop, ∀ ω,
      (testPair R (diskAndLeft L N s) N ω n).cost ν - (diskPair R N s ω n).cost ν ≤ F n ω := by
    filter_upwards [he,eventually_pair_eq ν ha hu hv hs hN] with n hn' hh
    intro ω
    change (jointPair L R N s ω n).cost ν - _ ≤ _
    rw [(hh ω).1,(hh ω).2]
    exact hn' ω
  have hi := ht.average_lower ν hΩ (hd.symm.mono le_rfl (le_join_left _ _))
    ha.right ha.right_inside hr hs hN hx' (hx.integrable hΩ (hd.symm.mono hx' le_rfl))
    (fun _ => sampleContact_integrable _ _ _ _) hn hle hy
  filter_upwards [hi] with n hi
  rw [scaledContact,contact_eq_integral]
  exact hi

theorem ProbeTrials.charge_le_contact (ν : CriticalState) (hΩ : ‖Ω‖ = 1) (hchain : Approximable D)
    (ha : ArmProbe r u v L R) (hr : 0 < r) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : Tendsto s atTop (𝓝 r)) (hN : Tendsto N atTop atTop)
    (ht : ProbeTrials Ω A D (join D B) R (diskAndLeft L N s) N s)
    (hd : Apart (join D B) A) (hap : Approximable A) (hbp : Approximable B) (hdb : Apart D B) :
    chargeAt Ω D (join D B) A ≤ contactLimit (planeEntropy ν) N s u v := by
  have hf := ht.finite_disk ν hΩ (hd.symm.mono le_rfl (le_join_left _ _))
    ha.right ha.right_inside hr hs hN
  apply hf.charge_le_of_matrix hΩ hchain hap hbp hdb hd
  intro X hx hx'
  exact ofReal_le_contactLimit fun _ hy =>
    ht.matrix_le_contact ν hΩ ha hr hu hv hs hN hd hx hx' hy

/-- Exhausting the two arms from within. The approximating subalgebras
need only converge after adjoining the disk. In particular there is no
requirement to place a prescribed matrix factor inside a smaller region. -/
structure InteriorTrials (Ω : H) (D X Y : VonNeumannAlgebra H)
    (r u v : ℝ) (N s : ℕ → ℝ) where
  disk : Approximable D
  full : Approximable Y
  left : ℕ → VonNeumannAlgebra H
  right : ℕ → VonNeumannAlgebra H
  left_matrix : ∀ i, Approximable (left i)
  right_matrix : ∀ i, Approximable (right i)
  left_le : ∀ i, left i ≤ X
  right_le : ∀ i, right i ≤ Y
  left_inner : Inner Ω (fun i => join D (left i)) (join D X)
  right_inner : Inner Ω (fun i => join D (right i)) (join D Y)
  disk_left : Apart D X
  apart : Apart (join D X) Y
  probes : ∀ i j, ∃ (L R : Set ℂ), ArmProbe r u v L R ∧
    ProbeTrials Ω (right j) D (join D (left i)) R (diskAndLeft L N s) N s

/-- Lower semicontinuity for the full contact reading along a sequence
of scales, including a moving radius. -/
theorem InteriorTrials.le_contactLimit (ht : InteriorTrials Ω D X Y r u v N s) (ν : CriticalState)
    (hΩ : ‖Ω‖ = 1) (hr : 0 < r) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : Tendsto s atTop (𝓝 r)) (hN : Tendsto N atTop atTop) :
    chargeAt Ω D (join D X) Y ≤ contactLimit (planeEntropy ν) N s u v := by
  apply charge_le_of_exhaustion hΩ ht.disk ht.full ht.left_matrix ht.right_matrix
    ht.left_le ht.right_le ht.left_inner ht.right_inner ht.disk_left ht.apart
  intro i j
  obtain ⟨L,R,ha,hp⟩ := ht.probes i j
  exact hp.charge_le_contact ν hΩ ht.disk ha hr hu hv hs hN
    (ht.apart.mono (join_mono le_rfl (ht.left_le i)) (ht.right_le j))
    (ht.right_matrix j) (ht.left_matrix i) (ht.disk_left.mono le_rfl (ht.left_le i))

theorem InteriorTrials.short_bound (ht : InteriorTrials Ω D X Y r u v N s) (ν : CriticalState)
    (hΩ : ‖Ω‖ = 1) (hr : 0 < r) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : Tendsto s atTop (𝓝 r)) (hN : Tendsto N atTop atTop)
    {g : ℝ} (hg : Tendsto (fun n => N n * contactRate (planeEntropy ν) (N n*s n)) atTop (𝓝 g)) :
    chargeAt Ω D (join D X) Y ≤ ENNReal.ofReal (min u v * g) :=
  (ht.le_contactLimit ν hΩ hr hu hv hs hN).trans
    (contactLimit_le_of_tendsto (planeStripEntropy ν) hr hN hs hu hv hg)

end UniqueCFT.ContactTransfer
end
