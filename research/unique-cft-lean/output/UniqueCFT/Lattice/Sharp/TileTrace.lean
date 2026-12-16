module

public import UniqueCFT.Lattice.Sharp.TileReport
public import UniqueCFT.Lattice.Sharp.Trace
import IsingI.Moments

/-!
# Recovery of a physical tile report on a single copy

The underlying sample may be coupled to any additional variables. Each
coordinate is a fixed physical magnetic window. The conversion factor
has a positive limit, also for the rounded shell radius.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Sharp

open Filter MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Narrow.Germ
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a ℓ : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {T : Finset Site} {h ρ l η : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ : ℕ → Ω → SpinConfiguration} {F : ↥T → Ω → ℝ}

theorem tile_signal_tendsto (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) (hh : 0 < h) (hρ : 0 < ρ)
    (hℓ : Tendsto (fun n => a n * ℓ n) atTop (𝓝 ρ))
    (ht : ∀ k : ↥T, ∀ᵐ ω ∂P, Tendsto (fun n =>
      windowSpin ν p (a n) (tile (a n) h k.val) (σ n ω)) atTop (𝓝 (F k ω))) :
    ∀ᵐ ω ∂P, Tendsto (fun n => tileSignal ν T (hμ.1.1 n) hh (ℓ n) (σ n ω))
      atTop (𝓝 (limitSignal K ρ (fun _ => h ^ 3) F ω)) := by
  filter_upwards [ae_all_iff.mpr ht] with ω hω
  let y n := tileSignal ν T (hμ.1.1 n) hh (ℓ n) (σ n ω)
  have ht' : Tendsto (fun n => fun k => y n k) atTop
      (𝓝 fun k => limitFactor K ρ (h ^ 3) * F k ω) := by
    refine tendsto_pi_nhds.mpr fun k => ?_
    refine ((tendsto_traceFactor hμ hK hρ (pow_pos hh 3) hℓ
      (tendsto_tile_count hμ.1 hh k.val)).mul (hω k)).congr' ?_
    filter_upwards [IsingI.eventually_normalization_pos ν p hμ.1] with n hn
    have ht₀ := cellSignal_window (hμ.1.1 n) hn (ℓ n) (tileLabel T (hμ.1.1 n) hh) (σ n ω) k
    rw [tileLabel_sites] at ht₀
    exact ht₀.symm
  exact ((PiLp.continuous_toLp 2 (fun _ : ↥T => ℝ)).tendsto _).comp ht'

theorem band_signal_tendsto (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) (hh : 0 < h)
    (hη : 0 < η) (hs : η < l / 10) {M : ℕ} (hM : 1 ≤ M)
    (ht : ∀ k : ↥T, ∀ᵐ ω ∂P, Tendsto (fun n =>
      windowSpin ν p (a n) (tile (a n) h k.val) (σ n ω)) atTop (𝓝 (F k ω))) :
    ∀ᵐ ω ∂P, Tendsto (fun n =>
      tileSignal ν T (hμ.1.1 n) hh ((Narrow.Germ.radius (a n) l η : ℝ) / M) (σ n ω))
      atTop (𝓝 (limitSignal K ((l / 2 - η / 2) / M) (fun _ => h ^ 3) F ω)) := by
  have hq : 0 < l / 2 - η / 2 := by linarith
  have hM' : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  refine tile_signal_tendsto hμ hK hh (div_pos hq hM') ?_ ht
  simp only [← mul_div_assoc, Narrow.Germ.radius]
  exact (tendsto_floor_distance hμ.1 hq tendsto_const_nhds).div_const M

end UniqueCFT.Sharp

end
