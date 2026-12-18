module

public import StressTensor.Native.Cut.Estimate
public import StressTensor.Native.Fourier.Pair
public import StressTensor.Affine.Fixed
import NonzeroQFT.Magnetization

/-! One fixed relative width and cutoff, with an arbitrary underlying
positive fine mesh. Its Fourier data consist of ordinary finite-grid
expectations in the magnetic witness unit. -/

@[expose] public section
noncomputable section
namespace StressTensor.Native.Cut

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal shiftReading)
open MeasureTheory StressTensor.Affine
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {Δ : ℝ} {ρ : RealTest} {R M : ℝ} {s : ℕ} {A : Tensor}

open QFTInfra.WightmanAxiom (WightmanFamily)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (continuous_rawMagnetization)
open StressTensor.Native.Fourier

structure Stage where
  R : ℕ → ℝ
  s : ℕ → ℕ
  δ : ℝ
  M : ℝ
  pos : ∀ n, 0 < R n
  grow : Tendsto R atTop atTop
  wide : Tendsto s atTop atTop
  odd : ∀ᶠ n in atTop, Odd (s n)
  ratio : Tendsto (fun n => (s n : ℝ) / R n) atTop (𝓝 δ)
  positive : 0 < δ
  cutoff : 4 ≤ M
  margin : δ * M < 1/16

namespace Stage

variable (d : Stage) {z : ℝ → NormalizationFactor} {W : WightmanFamily 2}
    {l : Values}

def mesh (n : ℕ) : ℝ := (d.R n)⁻¹

theorem vanishes : IsVanishingMesh d.mesh :=
  ⟨fun n => inv_pos.mpr (d.pos n), tendsto_inv_atTop_zero.comp d.grow⟩

theorem fits : ∀ᶠ n in atTop, (d.s n:ℝ) * d.M ≤ d.R n / 16 := by
  filter_upwards [(d.ratio.mul_const d.M).eventually_le_const d.margin] with n hn
  rw [div_mul_eq_mul_div, div_le_iff₀ (d.pos n)] at hn
  linarith only [hn]

def input (ν : CriticalState) (ρ : RealTest) (n : ℕ) : Tensor →ₗ[ℝ] Mirror.Ambient ν :=
  source ν ρ (d.R n) (d.s n) d.M

theorem bounded (ρ : RealTest) (h : MassBound ν A) :
    ∃ B : ℝ, ∀ᶠ n in atTop, ‖d.input ν ρ n A‖ ≤ B := by
  have ht : Tendsto (fun n => (d.mesh n)⁻¹ / (d.s n:ℝ)) atTop (𝓝 d.δ⁻¹) := by
    simpa only [mesh,inv_inv,inv_div] using d.ratio.inv₀ d.positive.ne'
  have hh := source_bounded ρ d.vanishes (M := fun _ => d.M) d.wide d.odd
    (Eventually.of_forall fun _ => d.cutoff)
    ⟨_, ht.eventually_le_const (lt_add_one _)⟩ h
  simpa only [input,mesh,inv_inv] using hh

theorem local_input (ν : CriticalState) (ρ : RealTest) (A : Tensor) :
    Supported d.mesh (fun n => d.input ν ρ n A) := by
  have hf : ∀ᶠ n in atTop, (d.s n:ℝ) * d.M ≤ (d.mesh n)⁻¹ / 16 := by
    simpa only [mesh,inv_inv] using d.fits
  have hm : 0 ≤ d.M := le_trans (by norm_num) d.cutoff
  simpa only [input,mesh,inv_inv] using supported (ν := ν) ρ A d.vanishes
    (M := fun _ => d.M) (Eventually.of_forall fun _ => hm) hf

def sensor (z : ℝ → NormalizationFactor) (b : Bool) (f : RealTest) (n : ℕ)
    (σ : SpinConfiguration) : ℝ :=
  wave b ((z (d.R n)⁻¹ : ℝ) * rawMagnetization (d.R n)⁻¹ σ f)

theorem sensor_mem (ν : CriticalState) (z : ℝ → NormalizationFactor) (b : Bool)
    (f : RealTest) (n : ℕ) : MemLp (d.sensor z b f n) 2 ν.val.toMeasure := by
  have hm : Measurable (d.sensor z b f n) :=
    (wave_continuous b).measurable.comp (measurable_const.mul
      ((continuous_eval_const f).measurable.comp
        (continuous_rawMagnetization (inv_pos.mpr (d.pos n))).measurable))
  exact MemLp.of_bound hm.aestronglyMeasurable 1
    (ae_of_all _ fun σ => by rw [Real.norm_eq_abs]; exact wave_bound _ _)

def Moments (ν : CriticalState) (z : ℝ → NormalizationFactor) (ρ : RealTest) (l : Values) : Prop :=
  ∀ A b (f : UnitTest), Tendsto
    (fun n => cut ν ρ A (d.sensor z b f.val n) (d.R n) (d.s n) d.M)
      atTop (𝓝 (l A b f))

variable {d}

theorem Moments.original (h : d.Moments ν z ρ l) (A : Tensor) :
    ZMomentLimit z d.mesh (fun n => d.input ν ρ n A) (l A) :=
  fun b f => (h A b f).congr fun n => (source_pair (d.sensor_mem ν z b f.val n)).symm

theorem Moments.form (h : d.Moments ν z ρ l) (hlim : IsMagneticCFTLimit ν z μ W Δ)
    (p : NormalizationTest) {η : FieldLaw} (hl : IsFullScalingLimit ν p η)
    (hm : ∀ A, MassBound ν A) :
    ∃ E : ExteriorForm η, Matches E (rescale (Joint.probeScale μ p)⁻¹ l) := by
  rw [Probe.unique hlim p hl]
  exact form_of_source hlim p d.vanishes h.original (fun A => d.bounded ρ (hm A))
    (d.local_input ν ρ)

end Stage
end StressTensor.Native.Cut
end
