module

public import UniqueCFT.Lattice.Sharp.TraceSpin
import IsingI.Moments

/-!
# Coupled convergence of a fixed list of cell reports

The assumptions on the windows are expressed in field units. The same
coupling can be used for all cell labels. The limits are multiplied by
the factors set by the axial two-point function and physical volumes.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Sharp

open Filter MeasureTheory Entropy Transfer QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a ℓ : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {ρ : ℝ}
    {κ : Type} [Fintype κ] [DecidableEq κ] {S : ℕ → Finset Site}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Copies P ν}
    {V : κ → ℝ} {F : κ → Ω → ℝ}

/-- The limiting signal is written in the coordinates of the standard
Gaussian noise, with the same labels as the lattice cells. -/
def limitSignal (K : CorrelationKernel) (ρ : ℝ) (V : κ → ℝ)
    (F : κ → Ω → ℝ) (ω : Ω) : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 fun k => limitFactor K ρ (V k) * F k ω

omit [DecidableEq κ] in
theorem measurable_limitSignal (K : CorrelationKernel) (ρ : ℝ) (V : κ → ℝ)
    (hF : ∀ k, Measurable (F k)) : Measurable (limitSignal K ρ V F) :=
  (PiLp.continuous_toLp 2 (fun _ : κ => ℝ)).measurable.comp
    (Measurable.of_eval fun k => (hF k).const_mul (limitFactor K ρ (V k)))

theorem tendsto_cellSignal (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) (hρ : 0 < ρ)
    (hℓ : Tendsto (fun n => a n * ℓ n) atTop (𝓝 ρ))
    (π : ∀ n, ↥(S n) → κ)
    (hV : ∀ k, 0 < V k)
    (hm : ∀ k, Tendsto (fun n => a n ^ 3 * ((cellSites (π n) k).card : ℝ)) atTop (𝓝 (V k)))
    (ht : ∀ k, ∀ᵐ ω ∂P, Tendsto (fun n =>
      windowSpin ν p (a n) (cellSites (π n) k) (firstSample Z n ω)) atTop (𝓝 (F k ω))) :
    ∀ᵐ ω ∂P, Tendsto (fun n =>
      cellSignal ν (ℓ n) (π n) (readPattern (S n) (firstSample Z n ω)))
      atTop (𝓝 (limitSignal K ρ V F ω)) := by
  filter_upwards [ae_all_iff.mpr ht] with ω hω
  let y n := cellSignal ν (ℓ n) (π n) (readPattern (S n) (firstSample Z n ω))
  have h : Tendsto (fun n => fun k => y n k) atTop
      (𝓝 fun k => limitFactor K ρ (V k) * F k ω) := by
    refine tendsto_pi_nhds.mpr fun k => ?_
    refine ((tendsto_traceFactor hμ hK hρ (hV k) hℓ (hm k)).mul (hω k)).congr' ?_
    filter_upwards [IsingI.eventually_normalization_pos ν p hμ.1] with n hn
    exact (cellSignal_window (hμ.1.1 n) hn (ℓ n) (π n) (firstSample Z n ω) k).symm
  exact ((PiLp.continuous_toLp 2 (fun _ : κ => ℝ)).tendsto _).comp h

/-- Produce a report trace directly from convergence of the normalized
magnetic windows on the first copy. -/
def volumeTrace (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) (hρ : 0 < ρ)
    (hℓ : Tendsto (fun n => a n * ℓ n) atTop (𝓝 ρ))
    (π : ∀ n, ↥(S n) → κ)
    (hV : ∀ k, 0 < V k)
    (hm : ∀ k, Tendsto (fun n => a n ^ 3 * ((cellSites (π n) k).card : ℝ)) atTop (𝓝 (V k)))
    (hF : ∀ k, Measurable (F k))
    (ht : ∀ k, ∀ᵐ ω ∂P, Tendsto (fun n =>
      windowSpin ν p (a n) (cellSites (π n) k) (firstSample Z n ω)) atTop (𝓝 (F k ω))) :
    SignalTrace Z (EuclideanSpace ℝ κ) where
  sites := S
  signal n := cellSignal ν (ℓ n) (π n)
  limit := limitSignal K ρ V F
  measurable := measurable_limitSignal K ρ V hF
  converges := tendsto_cellSignal hμ hK hρ hℓ π hV hm ht

end UniqueCFT.Sharp

end
