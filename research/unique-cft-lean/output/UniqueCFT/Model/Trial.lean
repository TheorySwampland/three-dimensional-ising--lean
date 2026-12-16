module

public import UniqueCFT.Model.Cost
public import UniqueCFT.Model.NetStrip
public import UniqueCFT.Lattice.ContactTransfer.Physical
public import UniqueCFT.Entropy.Pulse.RowTests
public import UniqueCFT.Entropy.Pulse.Net

/-!
# A single realization for the disk and the strip

The discrete trials for the two shapes can be made on a common
subsequence. The regular radius argument applies before any pulse
comparison, so the arm law is available when constructing each row.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter MeasureTheory Set Real TopologicalSpace
open Entropy Entropy.Sweep Entropy.PulseWord.Algebra Selection ContactTransfer StripWindow
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology ENNReal

variable {ν : CriticalState} {p : NormalizationTest} {α : ℝ}
    {t : ℕ → ℝ} {μ : FieldLaw} {y x : ℝ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H] {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}

/-- The cost profile used for one fixed magnetic tangent does not need
to be a function on the full set of tangent laws. -/
theorem BalancedTangent.arms_of_windows (h : BalancedTangent ν p α t μ y x)
    (hα : 0 < α) (hΩ : ‖Ω‖ = 1) (hl : PlanarLocal M) (hr : PlanarRigid Ω M)
    (hc : ∀ r : ℝ, 0 < r → CircleCover M r)
    (hw : WindowTrials Ω M (fun j => exp (t j))) :
    ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), StraightNet Ω M r ∧
      NetTrials Ω M r (fun j => exp (t j)) (fun _ => r) ∧
      ArmLaw (netContact Ω M r) (envelopeCost ν t (log r) / r) := by
  have hf := hw.finite ν hΩ (tendsto_exp_atTop.comp h.late)
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae
    (hf.ae_regular hΩ hl.isotone), log_quasiMeasurePreserving.tendsto_ae.eventually
    (h.envelope_finite hα)] with r hp he hh
  have hn := hl.straight hΩ hr (hc r hp)
  have ht := hw.net hΩ hf hl (hc r hp) he hp (s := fun _ => r) tendsto_const_nhds
  exact ⟨hn, ht, ht.armLaw_of_log ν hΩ hn h.late hp hh le_rfl⟩

namespace Entropy.Pulse

open Geometry.Wedge Geometry.Pulse

variable {N : Net H}

/-- The strip rate in the physical net at separation w. -/
def bandRate (Ω : H) (N : Net H) (w : ℝ) : ℝ :=
  canonicalRate (reading Ω (planeNet N)) w

/-- Step schedules read in the rest frame of the common disk. -/
def HasRows (Ω : H) (N : Net H) : Prop :=
  ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), ∃ (L : ℝ)
    (q : Row N Ω (netContact Ω (planeNet N) r) r L (bandRate Ω N (2*r))), q.Tests

theorem HasRows.comparison (hu : HasRows Ω N) (h : BalancedTangent ν p α t μ y x)
    (hα : 0 < α) (v : Vacuum Ω) (hl : Local N.alg) (hJ : Reflection N Ω)
    (hm : PlanarLocal (planeNet N))
    (hr : PlanarRigid Ω (planeNet N)) (hc : ∀ r : ℝ, 0 < r → CircleCover (planeNet N) r)
    (hw : WindowTrials Ω (planeNet N) (fun j => exp (t j))) :
    NetComparison Ω (planeNet N) t (bandRate Ω N) := by
  filter_upwards [hu, h.arms_of_windows hα v.unit hm hr hc hw] with r hb he
  obtain ⟨L, p, hp⟩ := hb
  refine ⟨he.1, he.2.1, ?_⟩
  rw [diskAt_zero, planeNet_disk]
  exact ⟨p.pulseRow_of_tests v hl hJ hp he.2.2⟩

omit [SeparableSpace H] in
/-- The sharp cone limit applies to every admissible length and every
schedule, including schedules other than the one giving comparison. -/
theorem vanishes_of_saturation (hs : NetSaturation Ω (planeNet N) (bandRate Ω N))
    (v : Vacuum Ω) (hl : Local N.alg) (hJ : Reflection N Ω) :
    ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), ∀ (L : ℝ)
      (q : Row N Ω (netContact Ω (planeNet N) r) r L (bandRate Ω N (2*r))), q.Tests →
      Tendsto (fun n => (Schedule.terminal N Ω r L (q.τ n) (q.k n)).toReal) atTop (𝓝 0) := by
  filter_upwards [hs] with r he
  exact fun _ q ht => q.vanishing_of_tests v hl hJ ht he.2.1 he.2.2.1

end Entropy.Pulse

end UniqueCFT
end
