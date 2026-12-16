module

public import UniqueCFT.Model.Saturation
public import UniqueCFT.Lattice.ContactTransfer.Log
public import UniqueCFT.Entropy.Contact.Refinement
public import UniqueCFT.Selection.Kernel.Radius
import Mathlib.Tactic.FieldSimp

/-!
# Equality of the actual contact slope and the strip rate

The joint input at a physical radius consists of bounded-window trials,
straight tubes with removable seams and refinements of one pulse row.
On the sequence selected on the critical lattice, these data imply
equality and zero terminal loss at almost every radius.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Selection Entropy Entropy.Sweep Entropy.PulseWord.Algebra ContactTransfer
open Filter Set Real MeasureTheory TopologicalSpace
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology ENNReal

variable {ν : CriticalState} {p : NormalizationTest} {α : ℝ}
    {t : ℕ → ℝ} {μ : FieldLaw} {y x : ℝ} {i : FieldLaw → ℝ → ℝ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}

/-- For each fixed radius use the original magnetic sequence. The pulse
refinement is performed on the continuum side of the comparison. -/
structure RadiusComparison (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (t : ℕ → ℝ)
    (r z : ℝ) : Prop where
  straight : StraightNet Ω M r
  tests : NetTrials Ω M r (fun j => exp (t j)) (fun _ => r)
  row : Nonempty (PulseRow Ω (M (diskAt r 0)) (netContact Ω M r) z)

/-- A vacuum net may be chosen on each tangent. Exceptional radii may
depend on the law and on the original sequence. -/
def NetComparison (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (t : ℕ → ℝ)
    (j : ℝ → ℝ) : Prop :=
  ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), RadiusComparison Ω M t r (j (2*r))

def NetSaturation (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (j : ℝ → ℝ) : Prop :=
  ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)),
    SaturatedDisk Ω (M (diskAt r 0)) (netContact Ω M r) (j (2*r))

variable [SeparableSpace H]

theorem BalancedTangent.arm_comparison (h : BalancedTangent ν p α t μ y x) (hα : 0 < α)
    (v : Vacuum Ω) (ht : NetComparison Ω M t (i μ)) :
    ∀ᵐ s, ArmLaw (netContact Ω M (exp s)) ((contactEnvelope ν t s).toReal / exp s) ∧
      RadiusComparison Ω M t (exp s) (i μ (2*exp s)) := by
  filter_upwards [h.envelope_finite hα, ae_exp_iff.mpr ht] with s hf hs
  refine ⟨hs.tests.armLaw_of_log ν v.unit hs.straight h.late (exp_pos _) hf ?_, hs⟩
  rw [log_exp]
  exact le_rfl

theorem BalancedTangent.reverse_comparison (h : BalancedTangent ν p α t μ y x) (hα : 0 < α)
    (v : Vacuum Ω) (ht : NetComparison Ω M t (i μ)) :
    ∀ᵐ s, stripDensity i μ s ≤ (contactEnvelope ν t s).toReal := by
  filter_upwards [h.arm_comparison hα v ht] with s hs
  have he := (hs.2.row.some.strip_le_slope v hs.1).trans hs.1.slope_bound
  rw [stripDensity, mul_comm]
  exact (le_div_iff₀ (exp_pos _)).mp he

/-- Both mean values are equal and every admissible pulse comparison
at almost every radius has vanishing terminal information. -/
theorem BalancedTangent.net_saturation (h : BalancedTangent ν p α t μ y x) (hα : 0 < α)
    (hi : HasStripReading ν p i) (v : Vacuum Ω) (ht : NetComparison Ω M t (i μ)) :
    y = x ∧ NetSaturation Ω M (i μ) := by
  obtain ⟨he, hg⟩ := h.saturates_ae hi hα (h.reverse_comparison hα v ht)
  refine ⟨he, ae_exp_iff.mp ?_⟩
  filter_upwards [h.arm_comparison hα v ht, hg] with s hs hsu
  refine saturatedDisk_of_upper v hs.1 hs.2.row ?_
  rw [hsu, stripDensity, mul_div_cancel_left₀ _ (exp_pos _).ne']

end UniqueCFT
end
