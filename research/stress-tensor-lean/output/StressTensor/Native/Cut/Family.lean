module

public import StressTensor.Native.Cut.Unit

/-! Construct an admissible sequence directly from integer cutoffs.
There is only one cutoff per fixed relative width. The exact spin flip
identity supplies every sine test for free. -/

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
open StressTensor.Native.Fourier
open Probe.Coarse (boxCutoff boxCutoff_small boxCutoff_gt width width_odd
  width_ratio width_tendsto)

variable {ω : ℝ} {z : ℝ → NormalizationFactor}

theorem stages (hω : 0 < ω) (hu : ω < 1) :
    ∃ d : ℕ → Stage, Tendsto (fun j => (d j).δ) atTop (𝓝[>] 0) ∧
      (∀ j, (d j).δ^(-ω) < (d j).M) ∧ (∀ j, ∃ L : ℕ, (d j).M = (L : ℝ)) := by
  have hpow : Tendsto (fun δ : ℝ => δ^(-ω)) (𝓝[>] 0) atTop := by
    simpa only [Function.comp_def,Real.rpow_neg_eq_inv_rpow] using
      (tendsto_rpow_atTop hω).comp tendsto_inv_nhdsGT_zero
  have ht : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ 4 ≤ (boxCutoff ω δ : ℝ) ∧
      δ * (boxCutoff ω δ : ℝ) < 1/16 := by
    filter_upwards [self_mem_nhdsWithin,hpow.eventually (eventually_ge_atTop 4),
      (boxCutoff_small hu).eventually_lt_const (by norm_num : (0:ℝ) < 1/16)]
      with δ hd h1 h2
    exact ⟨hd,h1.trans (boxCutoff_gt ω hd).le,h2⟩
  obtain ⟨δ,hδ,hd⟩ := exists_seq_forall_of_frequently ht.frequently
  let R (n : ℕ) := (n : ℝ) + 1
  have hR : Tendsto R atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num))
      tendsto_natCast_atTop_atTop
  let d : ℕ → Stage := fun j => {
    R := R
    s := fun n => width 1 (δ j) (R n)
    δ := δ j
    M := boxCutoff ω (δ j)
    pos := fun n => by dsimp [R]; positivity
    grow := hR
    wide := (width_tendsto odd_one (hd j).1).comp hR
    odd := Eventually.of_forall fun _ => width_odd odd_one _ _
    ratio := (width_ratio odd_one (hd j).1).comp hR
    positive := (hd j).1
    cutoff := (hd j).2.1
    margin := (hd j).2.2 }
  exact ⟨d,hδ,fun j => boxCutoff_gt ω (hd j).1,fun j => ⟨boxCutoff ω (δ j),rfl⟩⟩

def Cosines (d : Stage) (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (ρ : RealTest) : Prop :=
  ∀ A (f : UnitTest), ∃ L : ℝ, Tendsto
    (fun n => cut ν ρ A (d.sensor z false f.val n) (d.R n) (d.s n) d.M) atTop (𝓝 L)

theorem Cosines.moments {d : Stage} (h : Cosines d ν z ρ) :
    ∃ l, d.Moments ν z ρ l := by
  choose D hD using h
  let l : Values := fun A b f => if b then 0 else D A f
  refine ⟨l,?_⟩
  intro A b f
  cases b
  · exact hD A f
  change Tendsto _ atTop (𝓝 (0 : ℝ))
  exact tendsto_const_nhds.congr fun n =>
    (Local.sine_cut ν z ρ A (d.pos n) (d.s n) d.M f.property.1).symm

end StressTensor.Native.Cut
end
