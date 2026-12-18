module

public import StressTensor.Joint.Spin.Limit
public import StressTensor.Kernel.Main
public import StressTensor.Joint.Main
import UniqueCFT.Limit.TestChange
import UniqueCFT.Field.Scale

/-! A family of magnetic exterior predictors on a single underlying field,
for all real positive radii and all centers. This discharges the magnetic
half of the one-insertion criterion without a spatial regularity hypothesis. -/

@[expose] public section
noncomputable section
namespace StressTensor.Joint

open MeasureTheory Filter QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Transfer UniqueCFT.Coupling
open KernelScale (space)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {η μ : FieldLaw}
    {z : ℝ → NormalizationFactor} {R : WightmanFamily 2} {Δ : ℝ}
    {x : Point 2} {ρ : ℝ} {v u : Lp ℝ 2 η.toMeasure}

/-- One point representative, uniquely fixed by the selected realization law. -/
theorem MagneticAt.unique (hl : IsFullScalingLimit ν p η)
    (hu : MagneticAt ν p η z x ρ u) (hv : MagneticAt ν p η z x ρ v) : u = v := by
  obtain ⟨_, w, o, ht⟩ := reference (ν := ν) hl x
  exact (bulkMap η).injective (tendsto_nhds_unique (hu w o ht) (hv w o ht))

/-- The very same projection belongs to the field carried by every
arbitrarily small outward thickening of its defining layer. -/
theorem MagneticAt.local (hl : IsFullScalingLimit ν p η) (hs : IsScaleCovariant η Δ)
    (hv : MagneticAt ν p η z x ρ v) (hρ : 0 < ρ) {t : ℝ} (ht : ρ < t) :
    v ∈ space η (Metric.ball x t) := by
  obtain ⟨a, w, o, ho⟩ := reference (ν := ν) hl x
  have h := hv w o ho
  have hproj := (Kernel.cubic w hs).inside ho (hρ.trans ht) h
  have hi : ∀ᶠ j in atTop, UniqueCFT.Transfer.shell (o j) (layer ρ (a j)) ⊆
      Kernel.inner a o t j := by
    filter_upwards [w.limit.1.2.eventually_lt_const (sub_pos.mpr ht)] with j hj i hi
    rw [Kernel.mem_inner, UniqueCFT.Transfer.mem_shell.mp hi, layer]
    apply Nat.le_floor
    rw [le_div_iff₀ (w.limit.1.1 j)]
    push_cast
    have hp := (le_div_iff₀ (w.limit.1.1 j)).mp
      (Nat.floor_le (div_nonneg hρ.le (w.limit.1.1 j).le))
    linarith
  have he := tendsto_nhds_unique (hproj.congr' (hi.mono fun j hj =>
    (spinSpace (w.measure j) (Kernel.inner a o t j)).starProjection_eq_self_iff.mpr
      (Kernel.spin_mono w hj ((spinSpace (w.measure j)
        (shell (o j) (layer ρ (a j)))).starProjection_apply_mem _)))) h
  exact (bulkMap η).injective he ▸ (space η (Metric.ball x t)).starProjection_apply_mem v

def MagneticFamily (ν : CriticalState) (p : NormalizationTest) (η : FieldLaw)
    (z : ℝ → NormalizationFactor) (V : Point 2 → ℝ → Lp ℝ 2 η.toMeasure) : Prop :=
  ∀ x : Point 2, ∀ ρ : ℝ, 0 < ρ →
    V x ρ ∈ space η {y | ρ < dist y x} ∧ MagneticAt ν p η z x ρ (V x ρ)

/-- All magnetic states for any fixed variance law. No restriction to
a particular subsequence or a chosen rounding convention. -/
theorem magnetic_family (h : IsMagneticCFTLimit ν z μ R Δ)
    (hl : IsFullScalingLimit ν p η) (hs : IsScaleCovariant η Δ) :
    ∃ V, MagneticFamily ν p η z V := by
  have hex (x : Point 2) (ρ : ℝ) : ∃ v : Lp ℝ 2 η.toMeasure, 0 < ρ →
      v ∈ space η {y | ρ < dist y x} ∧ MagneticAt ν p η z x ρ v := by
    by_cases hr : 0 < ρ
    · obtain ⟨v,hv⟩ := magnetic_at h hl (fun w => Kernel.cubic w hs) x hr
      exact ⟨v, fun _ => hv⟩
    exact ⟨0, fun h' => (hr h').elim⟩
  choose V hv using hex
  exact ⟨V,hv⟩

/-- A witness for each probe. The original witness enters only through
its nonzero full weak limit, its unit kernel and its dilation law. -/
theorem magnetic_in_probe (h : IsMagneticCFTLimit ν z μ R Δ) (p : NormalizationTest) :
    ∃ η : FieldLaw, IsFullScalingLimit ν p η ∧ IsScaleCovariant η Δ ∧
      ∃ V, MagneticFamily ν p η z V := by
  obtain ⟨c,_,hl⟩ := UniqueCFT.exists_full_scaling_limit_of_weak h.1.1 h.2.1.nonzero p
  have hs := UniqueCFT.scale_covariant_rescale h.2.2.1.1 c
  exact ⟨_,hl,hs,magnetic_family h hl hs⟩

/-- The only remaining one-slot convergence test is for the stress. -/
def StressAt (ν : CriticalState) (p : NormalizationTest) (η : FieldLaw)
    (L : ℝ → ℝ × ℝ) (B : Point 2 → ℝ → Tensor → Lp ℝ 2 η.toMeasure) : Prop :=
  ∀ {a : ℕ → ℝ} (w : Realization ν p a η) (x : Point 2) (o : ℕ → Site),
    Tendsto (fun j => latticePoint (a j) (o j)) atTop (𝓝 x) →
    ∀ ρ : ℝ, 0 < ρ → ∀ A : Tensor, Tendsto
      (fun j => pull w j ρ (stress_local (L (a j)⁻¹) (a j) (o j) A))
      atTop (𝓝 (bulkMap η (B x ρ A)))

theorem strong_of_stress {L : ℝ → ℝ × ℝ} {D : ShellData η}
    (hw : StressAt ν p η L D.stress) (hv : MagneticFamily ν p η z D.magnetic) :
    Strong ν p η z L D := by
  intro a w x o ho ρ hρ
  exact ⟨hw w x o ho ρ hρ, (hv x ρ hρ).2 w o ho⟩

end StressTensor.Joint
end
