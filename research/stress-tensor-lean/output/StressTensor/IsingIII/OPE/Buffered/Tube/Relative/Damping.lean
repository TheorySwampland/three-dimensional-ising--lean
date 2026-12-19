module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Vector.Damping
import OSReconstruction.SCV.SchwartzComplete

/-! Joint convergence of the cone damping and a moving Schwartz test.
The ray cutoff makes every positive-height multiplier continuous on the
whole Schwartz space. Pointwise convergence then controls moving inputs. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open Filter
open scoped Topology

/-- Dampen a varying spectral test along an interior ray. The values of
both the approximants and their limit are prescribed on the dual cone. -/
theorem exists_damping_of_tendsto {m : ℕ} (C : Set (Fin m → ℝ))
    (η : Fin m → ℝ) (hη : η ∈ C)
    (g : ℝ → SchwartzMap (Fin m → ℝ) ℂ) (g₀ : SchwartzMap (Fin m → ℝ) ℂ)
    (h : Tendsto g (𝓝[>] 0) (𝓝 g₀)) :
    ∃ (L : SchwartzMap (Fin m → ℝ) ℂ) (Φ : ℝ → SchwartzMap (Fin m → ℝ) ℂ),
      (∀ ξ ∈ DualConeFlat C, L ξ = g₀ ξ) ∧
      (∀ ε > 0, ∀ ξ ∈ DualConeFlat C, Φ ε ξ =
        Complex.exp (-(ε : ℂ) * (etaPairingCLM η ξ : ℂ)) * g ε ξ) ∧
      Tendsto Φ (𝓝[>] 0) (𝓝 L) := by
  let P := etaPairingCLM η
  let A := SchwartzMap.smulLeftCLM ℂ (fun ξ => ((dualConeCutoff C).val ξ : ℂ))
  let B := SchwartzMap.smulLeftCLM ℂ ((fun t : ℝ => (SCV.smoothCutoff t : ℂ)) ∘ P)
  let D := fun ε : ℝ =>
    (SchwartzMap.smulLeftCLM ℂ (SCV.psiZ ((ε : ℂ) * Complex.I) ∘ P)).comp A
  have hA (f : SchwartzMap (Fin m → ℝ) ℂ) (ξ) :
      A f ξ = ((dualConeCutoff C).val ξ : ℂ) * f ξ :=
    SchwartzMap.smulLeftCLM_apply_apply (dualConeCutoff_hasTemperateGrowthComplex (C := C)) f ξ
  have hB (f : SchwartzMap (Fin m → ℝ) ℂ) (ξ) :
      B f ξ = (SCV.smoothCutoff (P ξ) : ℂ) * f ξ :=
    SchwartzMap.smulLeftCLM_apply_apply
      (SCV.smoothCutoff_complex_hasTemperateGrowth.comp P.hasTemperateGrowth) f ξ
  have hb (f : SchwartzMap (Fin m → ℝ) ℂ) (ξ) (hξ : ξ ∈ DualConeFlat C) : B f ξ = f ξ := by
    have hp : 0 ≤ P ξ := by
      change 0 ≤ etaPairingCLM η ξ
      rw [etaPairingCLM_apply]
      exact (mem_dualConeFlat.mp hξ) η hη
    rw [hB, SCV.smoothCutoff_one_of_nonneg hp, Complex.ofReal_one, one_mul]
  have hD (f : SchwartzMap (Fin m → ℝ) ℂ) (ε : ℝ) (hε : 0 < ε) (ξ) :
      D ε f ξ = Complex.exp (-(ε : ℂ) * (P ξ : ℂ)) *
        (((dualConeCutoff C).val ξ : ℂ) * B f ξ) := by
    have ht : Function.HasTemperateGrowth (SCV.psiZ ((ε : ℂ) * Complex.I) ∘ P) :=
      (SCV.schwartzPsiZ ((ε : ℂ) * Complex.I) (by simpa using hε)).hasTemperateGrowth.comp
        P.hasTemperateGrowth
    have hi : Complex.I * ((ε : ℂ) * Complex.I) = -(ε : ℂ) := by
      rw [mul_left_comm, Complex.I_mul_I, mul_neg_one]
    unfold D
    rw [ContinuousLinearMap.comp_apply, SchwartzMap.smulLeftCLM_apply_apply ht,
      Function.comp_apply, SCV.psiZ_eq, hi, smul_eq_mul, hA, hB]
    ring
  have hfix (f : SchwartzMap (Fin m → ℝ) ℂ) :
      ∃ l : SchwartzMap (Fin m → ℝ) ℂ, (∀ ξ ∈ DualConeFlat C, l ξ = f ξ) ∧
        Tendsto (fun ε => D ε f) (𝓝[>] 0) (𝓝 l) := by
    obtain ⟨l, Ψ, hl, hΨ, hlim⟩ := exists_damping C η hη (B f)
    refine ⟨l, fun ξ hξ => (hl ξ hξ).trans (hb f ξ hξ), hlim.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε hε
    apply SchwartzMap.ext
    intro ξ
    exact (hΨ ε hε ξ).trans (hD f ε hε ξ).symm
  obtain ⟨L, hL, hlim⟩ := hfix g₀
  refine ⟨L, fun ε => D ε (g ε), hL, ?_, ?_⟩
  · intro ε hε ξ hξ
    rw [hD _ ε hε, hb _ ξ hξ, fixedConeCutoff_eq_one_on_dualCone _ hξ,
      Complex.ofReal_one, one_mul]
  · refine tendsto_of_seq_tendsto fun a ha => ?_
    let F : ℕ → SchwartzMap (Fin m → ℝ) ℂ →L[ℝ] SchwartzMap (Fin m → ℝ) ℂ :=
      fun n => (D (a n)).restrictScalars ℝ
    have hs := schwartz_withSeminorms ℝ (Fin m → ℝ) ℂ
    have he : UniformEquicontinuous (fun n f => F n f) := by
      refine hs.banach_steinhaus (𝓕 := F) ?_
      intro k f
      obtain ⟨l, _, hl⟩ := hfix f
      exact (((hs.continuous_seminorm k).tendsto l).comp (hl.comp ha)).bddAbove_range
    refine (hlim.comp ha).congr_uniformity ?_
    intro U hU
    change ∀ᶠ n : ℕ in atTop, (F n g₀, F n (g (a n))) ∈ U
    filter_upwards [(h.comp ha).eventually (he.equicontinuous g₀ U hU)] with n hn
    exact hn n

#check @exists_damping_of_tendsto
#print axioms exists_damping_of_tendsto

end StressTensor.IsingIII.OPE.Buffered.Tube
