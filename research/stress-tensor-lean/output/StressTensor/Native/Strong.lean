module

public import StressTensor.Native.Cylinder
public import StressTensor.Joint.Spin

/-! The one-slot strong criterion stated entirely in terms of original
lattice moments. The required second-moment bound is on some strictly
smaller predicted layer, never on the raw insertion. -/

@[expose] public section
noncomputable section
namespace StressTensor.Native

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ}

open UniqueCFT.Mixing UniqueCFT.Transfer UniqueCFT.Coupling
open MeasureTheory Joint

def ForecastBound (ν : CriticalState) (b : ℕ → ℝ) (o : ℕ → Site)
    (F : ℕ → SpinConfiguration → ℝ) (ρ : ℝ) : Prop :=
  ∃ t, 0 < t ∧ t < ρ ∧ ∃ C : ℝ, ∀ᶠ n in atTop,
    (∫ σ, Joint.forecast ν (layer t (b n)) (o n) (F n) σ ^ 2 ∂ν.val.toMeasure) ≤ C ^ 2

namespace Response

variable {hμ : IsSubsequentialScalingLimit ν p a μ}
    (hcf : IsConformalField μ Δ) (P : Response hμ hcf.1)
    {V : Point 2 → ℝ → Ambient μ} {b : ℕ → ℝ} {x : Point 2} {o : ℕ → Site}
    {ρ : ℝ} {A : Tensor} {F : ℕ → SpinConfiguration → ℝ}

theorem pull_limit (V : Point 2 → ℝ → Ambient μ) (w : Realization ν p b μ)
    (ho : Tendsto (fun n => latticePoint (b n) (o n)) atTop (𝓝 x)) (hρ : 0 < ρ)
    (hf : ∀ n, SpinLocal (stencil (o n)) (F n))
    (ht : P.TestLimit b F x hρ A) (hb : ForecastBound ν b o F ρ) :
    Tendsto (fun n => pull w n ρ (hf n)) atTop
      (𝓝 (bulkMap μ ((P.data V).stress x ρ A))) := by
  obtain ⟨t,hp,hle,C,hC⟩ := hb
  have he := (P.test_iff hcf V hρ).mp ht
  let u n := Kernel.lift w n (Mirror.reading ν (hf n))
  refine he.strong w hcf.1 ho hp hle hf (u := u)
    (fun n => Kernel.lift_ae w n (Mirror.reading_ae ν (hf n))) ?_ (M := |C|) ?_
    (P.stress_mem V x ρ A)
  · filter_upwards [layer_large w.limit.1 hp] with n hn
    intro i hi
    rw [Kernel.mem_inner]
    exact (mem_stencil.mp hi).trans (Nat.le_of_lt_succ hn)
  filter_upwards [hC] with n hn
  change ‖pull w n t (hf n)‖ ≤ |C|
  apply (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  rw [pull_norm_sq, sq_abs]
  exact hn

variable (L : ℝ → ℝ × ℝ)

/-- The scalar convergence and first forecast bound for a single
polarization on arbitrary moving lattice centers. -/
def Calibrated {hs : IsScaleCovariant μ Δ} (Q : Response hμ hs) (A : Tensor) : Prop :=
  ∀ {b : ℕ → ℝ}, IsVanishingMesh b → ∀ x : Point 2, ∀ o : ℕ → Site,
    Tendsto (fun n => latticePoint (b n) (o n)) atTop (𝓝 x) →
    ∀ ρ : ℝ, ∀ hρ : 0 < ρ,
    let F n := stress (L (b n)⁻¹) (b n) (o n) A
    Q.TestLimit b F x hρ A ∧ ForecastBound ν b o F ρ

theorem stress_at (V : Point 2 → ℝ → Ambient μ) (h : ∀ A, P.Calibrated L A) :
    StressAt ν p μ L (P.data V).stress := by
  intro b w x o ho ρ hρ A
  obtain ⟨ht,hb⟩ := h A w.limit.1 x o ho ρ hρ
  exact P.pull_limit hcf V w ho hρ
    (fun n => Joint.stress_local (L (b n)⁻¹) (b n) (o n) A) ht hb

theorem strong {z : ℝ → NormalizationFactor} (hv : MagneticFamily ν p μ z V)
    (h : ∀ A, P.Calibrated L A) : Strong ν p μ z L (P.data V) :=
  strong_of_stress (P.stress_at hcf L V h) hv

end Response
end StressTensor.Native
end
