module

public import UniqueCFT.Entropy.Contact.Arm
public import UniqueCFT.Lattice.ContactTransfer.Limit

/-! Planar contact transfer at a fixed physical radius. A common short-arm
bound is obtained from one approximating sequence. Other sequences may
then be used to compare all finite and half-infinite contacts from below. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.ContactTransfer

open Entropy Entropy.Sweep PulseWord.Algebra
open QFTModel.Ising3D Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology ENNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}
    {r u v y g : ℝ} {s N : ℕ → ℝ}

/-- Fixed interior tests are available for every positive pair of arms.
Indices are chosen after the two lengths have been specified. -/
def NetTrials (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (r : ℝ)
    (N s : ℕ → ℝ) : Prop :=
  ∀ u v : ℝ, 0 < u → 0 < v →
    Nonempty (InteriorTrials Ω (M (ball 0 r)) (M (leftArm r u)) (M (rightArm r v)) r u v N s)

theorem NetTrials.le_contactLimit (ht : NetTrials Ω M r N s) (ν : CriticalState)
    (hΩ : ‖Ω‖ = 1) (hr : 0 < r) (hu : 0 < u) (hv : 0 < v)
    (hs : Tendsto s atTop (𝓝 r)) (hN : Tendsto N atTop atTop) :
    cutContact Ω M r 0 u v ≤ contactLimit (planeEntropy ν) N s u v := by
  obtain ⟨hp⟩ := ht u v hu hv
  rw [cutContact,diskAt_zero,leftAt_zero,rightAt_zero]
  exact hp.le_contactLimit ν hΩ hr hu.le hv.le hs hN

theorem NetTrials.bound (ht : NetTrials Ω M r N s) (ν : CriticalState)
    (hΩ : ‖Ω‖ = 1) (hr : 0 < r)
    (hs : Tendsto s atTop (𝓝 r)) (hN : Tendsto N atTop atTop)
    (hg : Tendsto (fun n => N n * contactRate (planeEntropy ν) (N n*s n)) atTop (𝓝 g)) :
    ContactBound Ω M r g := by
  intro u v hu hv
  exact (ht.le_contactLimit ν hΩ hr hu hv hs hN).trans
    (contactLimit_le_of_tendsto (planeStripEntropy ν) hr hN hs hu.le hv.le hg)

theorem NetTrials.armLaw [SeparableSpace H] (ht : NetTrials Ω M r N s) (ν : CriticalState)
    (hΩ : ‖Ω‖ = 1) (hn : StraightNet Ω M r) (hr : 0 < r)
    (hs : Tendsto s atTop (𝓝 r)) (hN : Tendsto N atTop atTop)
    (hg : Tendsto (fun n => N n * contactRate (planeEntropy ν) (N n*s n)) atTop (𝓝 g)) :
    ArmLaw (netContact Ω M r) g := by
  have hpos : 0 ≤ g := by
    apply ge_of_tendsto hg
    filter_upwards [hN.eventually (eventually_gt_atTop 0),hs.eventually_const_lt hr] with n h1 h2
    exact mul_nonneg h1.le ((planeStripEntropy ν).straightSweep (mul_pos h1 h2)).nonneg
  exact hn.armLaw hΩ hpos (ht.bound ν hΩ hr hs hN hg)

theorem NetTrials.real_le_contactLimit (ht : NetTrials Ω M r N s) (ν : CriticalState)
    (hΩ : ‖Ω‖ = 1) (hr : 0 < r)
    (hs : Tendsto s atTop (𝓝 r)) (hN : Tendsto N atTop atTop) (u v : ℝ) :
    ENNReal.ofReal (netContact Ω M r u v) ≤ contactLimit (planeEntropy ν) N s u v := by
  unfold netContact
  split
  · next h =>
      exact (ENNReal.ofReal_toReal_le).trans (ht.le_contactLimit ν hΩ hr h.1 h.2 hs hN)
  · simp

theorem NetTrials.eventually_lt_contact (ht : NetTrials Ω M r N s) (ν : CriticalState)
    (hΩ : ‖Ω‖ = 1) (hr : 0 < r) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : Tendsto s atTop (𝓝 r)) (hN : Tendsto N atTop atTop)
    (hy : y < netContact Ω M r u v) :
    ∀ᶠ n in atTop, y < contact (planeEntropy ν) (N n*s n) (N n*u) (N n*v) :=
  eventually_lt_scaledContact (planeStripEntropy ν) hN hu hv
    (ht.real_le_contactLimit ν hΩ hr hs hN u v) hy

theorem NetTrials.eventually_lt_excess (ht : NetTrials Ω M r N s) (ν : CriticalState)
    (hΩ : ‖Ω‖ = 1) (hr : 0 < r) (hu : 0 ≤ u)
    (hs : Tendsto s atTop (𝓝 r)) (hN : Tendsto N atTop atTop)
    (hd : ArmLaw (netContact Ω M r) g) (hy : y < armLimit (netContact Ω M r) u) :
    ∀ᶠ n in atTop, y < excess (planeEntropy ν) (N n*s n) (N n*u) :=
  hd.eventually_lt_excess (planeStripEntropy ν) hN s hu
    (fun v _ => ht.real_le_contactLimit ν hΩ hr hs hN u v) hy

end UniqueCFT.ContactTransfer
end
