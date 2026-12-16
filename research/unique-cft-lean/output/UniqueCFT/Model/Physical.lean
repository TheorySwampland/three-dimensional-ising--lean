module

public import UniqueCFT.Model.Trial
public import UniqueCFT.Conformal.WordVacuum

/-!
# The saturated disk on a common sequence of physical windows

The complete chain, recovery, purification and modular laws follow from
the unit norm of the vacuum vector. The only spatial estimates used here
are the window comparisons and pulse schedules for this same net.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter Set MeasureTheory TopologicalSpace Real
open Entropy Entropy.Sweep Entropy.Pulse Entropy.PulseWord.Algebra
open Geometry.Wedge StripWindow ContactTransfer
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology ENNReal

variable {ν : CriticalState} {p : NormalizationTest} {α : ℝ}
    {t : ℕ → ℝ} {μ : FieldLaw} {y x : ℝ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H] {Ω : H} {N : Net H}

/-- The original extended-real charges converge to zero. This statement
rules out divergent terminal contacts without a truncation convention. -/
theorem NetSaturation.terminal_zero (hs : NetSaturation Ω (planeNet N) (bandRate Ω N))
    (hΩ : ‖Ω‖ = 1) (hl : Local N.alg) (hJ : Pulse.Reflection N Ω) :
    ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), ∀ (L : ℝ)
      (q : Row N Ω (netContact Ω (planeNet N) r) r L (bandRate Ω N (2*r))), q.Tests →
      Tendsto (fun n => Schedule.terminal N Ω r L (q.τ n) (q.k n)) atTop (𝓝 0) := by
  have v := vacuum hΩ
  filter_upwards [hs, vanishes_of_saturation hs v hl hJ] with r he hr
  intro L q ha
  have ht := ENNReal.tendsto_ofReal (hr L q ha)
  rw [ENNReal.ofReal_zero] at ht
  apply ht.congr
  intro n
  exact ENNReal.ofReal_toReal ((q.reads n).finite v hl hJ (q.lower n) (q.upper n)
    (fun i => (ha n i).some) he.2.1 q.positive)

/-- On any realization along an extraction of a balanced tangent the
actual strip and contact readings must be equal. -/
theorem BalancedTangent.physical_saturation (h : BalancedTangent ν p α t μ y x)
    (hα : 0 < α) {k : ℕ → ℕ} (hk : StrictMono k)
    (hl : Local N.alg) (hJ : Pulse.Reflection N Ω)
    (hm : PlanarLocal (planeNet N))
    (hc : ∀ r : ℝ, 0 < r → CircleCover (planeNet N) r)
    (hr : PlanarRigid Ω (planeNet N))
    (hs : Trials Ω (planeNet N) (fun j => exp (t (k j))))
    (hw : WindowTrials Ω (planeNet N) (fun j => exp (t (k j))))
    (hu : HasRows Ω N) :
    y = x ∧ NetSaturation Ω (planeNet N) (bandRate Ω N) := by
  have v := vacuum hs.unit
  have hi := hu.comparison (h.extract hk) hα v hl hJ hm hr hc hw
  exact h.net_saturation_of_trials hα hk
    (Matched.refl (tendsto_exp_atTop.comp (h.extract hk).late)) hs hr v hi

variable {ι E : Type*} [MeasurableSpace ι] {P : Measure ι} [IsFiniteMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The input can be stated solely in terms of the interior and exterior
comparison words from the critical spin coupling. -/
theorem BalancedTangent.physical_terminal (h : BalancedTangent ν p α t μ y x)
    (hα : 0 < α) {k : ℕ → ℕ} (hk : StrictMono k)
    (hl : Local N.alg) (hJ : Pulse.Reflection N Ω)
    (hm : PlanarLocal (planeNet N))
    (hc : ∀ r : ℝ, 0 < r → CircleCover (planeNet N) r)
    (hs : PhysicalWindows ν P E Ω (planeNet N) (fun j => exp (t (k j))))
    (hw : PhysicalContact ν P E Ω (planeNet N) (fun j => exp (t (k j))))
    (hu : HasRows Ω N) :
    y = x ∧ ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), ∀ (L : ℝ)
      (q : Row N Ω (netContact Ω (planeNet N) r) r L (bandRate Ω N (2*r))), q.Tests →
      Tendsto (fun n => Schedule.terminal N Ω r L (q.τ n) (q.k n)) atTop (𝓝 0) := by
  obtain ⟨he, hz⟩ := h.physical_saturation hα hk hl hJ hm hc hw.rigid hs.trials hw.trials hu
  exact ⟨he, hz.terminal_zero hs.unit hl hJ⟩

end UniqueCFT
end
