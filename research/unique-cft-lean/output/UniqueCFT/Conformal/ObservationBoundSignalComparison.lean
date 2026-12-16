module

public import UniqueCFT.Conformal.ObservationBoundSignalAligned

/-! Transfer convergence of spin tensor kernels to log likelihoods in
a common finite-dimensional observation space. The two lattices and the
input may have different mesh sizes, masks, and finite supports. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin

open MeasureTheory ProbabilityTheory Filter QFTModel.Ising3D
open scoped Topology

universe w

variable {ι : Type*} {E : ι → Type w}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  {S T U : ι → Finset Site}

/-- A common physical diameter and dose bound, on a tail of observations.
Every member can have its own observation scale R. -/
def BoundedFamily (l : Filter ι) (ν : CriticalState) (u : ∀ i, ↥(S i) → E i) : Prop :=
  ∃ L d : ℝ, 0 < L ∧ 0 < d ∧ ∀ᶠ i in l, ∃ R : ℝ, 1 ≤ R ∧ BoundedReadout ν R L d (u i)

namespace BoundedFamily

variable [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] [∀ i, FiniteDimensional ℝ (E i)]
  {l : Filter ι} {ν : CriticalState}
  {u : ∀ i, ↥(S i) → E i} {v : ∀ i, ↥(T i) → E i} {w : ∀ i, ↥(U i) → E i}

theorem amplified (hu : BoundedFamily l ν u) (t : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in l, RpowBound (stdGaussian (E i))
      (Mixture.density (mass ν (S i)) (fun ω => t • Signal.linear (u i) value ω)) 2 K := by
  obtain ⟨L, d, hL, hd, hb⟩ := hu
  obtain ⟨K, hK, h⟩ := exists_signal_second_moment.{w} ν hL hd t
  refine ⟨K, hK, ?_⟩
  filter_upwards [hb] with i hi
  obtain ⟨R, hR, hr⟩ := hi
  exact h R hR _ hr

theorem second (hu : BoundedFamily l ν u) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in l, RpowBound (stdGaussian (E i))
      (Mixture.density (mass ν (S i)) (Signal.linear (u i) value)) 2 K := by
  simpa only [one_smul] using hu.amplified 1

variable {κ : ι → Type*} [∀ i, Fintype (κ i)]

/-- The input can be any sequence of densities bounded in pure-noise L². -/
theorem log_zero (hu : BoundedFamily l ν u) (hv : BoundedFamily l ν v)
    (b : ∀ i, OrthonormalBasis (κ i) ℝ (E i))
    (ho : ∀ n, Tendsto (fun i => Mixture.momentDistanceSq (mass ν (S i)) (mass ν (T i))
      (Signal.linear (u i) value) (Signal.linear (v i) value) (b i) n) l (𝓝 0))
    {g : ∀ i, E i → ℝ} {G : ℝ}
    (hg : ∀ᶠ i in l, IsDensity (stdGaussian (E i)) (g i))
    (hG : ∀ᶠ i in l, RpowBound (stdGaussian (E i)) (g i) 2 G) :
    LimL2Bound l (fun i => densityMeasure (stdGaussian (E i)) (g i))
      (fun i y => Real.log (Mixture.density (mass ν (T i)) (Signal.linear (v i) value) y) -
        Real.log (Mixture.density (mass ν (S i)) (Signal.linear (u i) value) y)) 0 := by
  obtain ⟨A, hA, h₁⟩ := hu.amplified (Mixture.amplification 1)
  obtain ⟨B, _, h₂⟩ := hv.amplified (Mixture.amplification 1)
  exact Mixture.limL2Bound_log_zero_of_amplification (fun i => mass ν (S i))
    (fun i => mass ν (T i)) (fun i => Signal.linear (u i) value)
    (fun i => Signal.linear (v i) value) b (fun _ => mass_nonneg ν _) (fun _ => mass_sum ν _)
    (fun _ => mass_nonneg ν _) (fun _ => mass_sum ν _)
    (hA.le.trans (le_max_left A B))
    ((h₁.and h₂).mono fun _ h => ⟨h.1.mono (le_max_left _ _), h.2.mono (le_max_right _ _)⟩)
    ho hg hG

/-- In particular the true input can be another bounded signal family. -/
theorem log_zero_of_input (hu : BoundedFamily l ν u) (hv : BoundedFamily l ν v)
    (hw : BoundedFamily l ν w) (b : ∀ i, OrthonormalBasis (κ i) ℝ (E i))
    (ho : ∀ n, Tendsto (fun i => Mixture.momentDistanceSq (mass ν (S i)) (mass ν (T i))
      (Signal.linear (u i) value) (Signal.linear (v i) value) (b i) n) l (𝓝 0)) :
    LimL2Bound l (fun i => densityMeasure (stdGaussian (E i))
      (Mixture.density (mass ν (U i)) (Signal.linear (w i) value)))
      (fun i y => Real.log (Mixture.density (mass ν (T i)) (Signal.linear (v i) value) y) -
        Real.log (Mixture.density (mass ν (S i)) (Signal.linear (u i) value) y)) 0 := by
  obtain ⟨_, _, hG⟩ := hw.second
  exact hu.log_zero hv b ho (Eventually.of_forall fun i =>
    Mixture.isDensity _ _ (mass_nonneg ν (U i)) (mass_sum ν (U i))) hG

end BoundedFamily

namespace AlignedGrid.Report

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} {G : AlignedGrid ν p μ Δ f s} (e : G.Report)

theorem boundedFamily (j : ℕ → Fin 3) :
    BoundedFamily atTop ν (fun n => e.site n (j n)) := by
  obtain ⟨L, d, hL, hd, h⟩ := e.eventually_boundedReadout
  exact ⟨L, d, hL, hd, h.mono fun n hn => ⟨_, by exact_mod_cast G.positive n, hn (j n)⟩⟩

theorem boundedFamily_masked (S : ℕ → Finset ↥(Tiling.grid G.N G.K)) (j : ℕ → Fin 3) :
    BoundedFamily atTop ν (fun n => e.maskedSite n (S n) (j n)) := by
  obtain ⟨L, d, hL, hd, h⟩ := e.eventually_bounded_mask
  exact ⟨L, d, hL, hd, h.mono fun n hn =>
    ⟨_, by exact_mod_cast G.positive n, hn (j n) (S n)⟩⟩

end AlignedGrid.Report
end UniqueCFT.Observation.Spin
end
