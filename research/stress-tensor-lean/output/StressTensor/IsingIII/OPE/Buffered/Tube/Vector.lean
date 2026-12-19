module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Vector.Basic
public import StressTensor.IsingIII.OPE.Buffered.Tube.Vector.Damping
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Strong boundary values for vacuum vectors. Each horizontal smear is the
image of a single Schwartz test. Continuity in that test gives norm convergence
without requiring any uniform bound on a family of scalar pairings. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open Filter MeasureTheory
open scoped Topology ComplexInnerProductSpace

variable {m : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (C : Set (Fin m → ℝ)) (ho : IsOpen C) (hv : Convex ℝ C) (hc : IsCone C)
    (hs : IsSalientCone C) (T : SchwartzMap (Fin m → ℝ) ℂ →L[ℂ] H)

/-- Identify the horizontal smear with the image of the damped Fourier test.
Scalar Fubini is sufficient because the pointwise transform fixes the test. -/
theorem value_smear (η : Fin m → ℝ) (hη : η ∈ C)
    (f : SchwartzMap (Fin m → ℝ) ℂ) (hf : HasCompactSupport (⇑f))
    (ε : ℝ) (hε : 0 < ε) (Φ : SchwartzMap (Fin m → ℝ) ℂ)
    (hΦ : ∀ ξ, Φ ξ = Complex.exp (-(ε : ℂ) * (etaPairingCLM η ξ : ℂ)) *
      (((dualConeCutoff C).val ξ : ℂ) * physicsFourierFlatCLM f ξ)) :
    T Φ = ∫ x : Fin m → ℝ, f x • value C ho hv hc hs T
      (fun i => (x i : ℂ) + (ε : ℂ) * (η i : ℂ) * Complex.I) := by
  let z := fun (x : Fin m → ℝ) i => (x i : ℂ) + (ε : ℂ) * (η i : ℂ) * Complex.I
  let g := fun x => multiDimPsiZExt C ho hv hc hs (z x)
  have hg : Continuous g := continuous_multiDimPsiZExt_comp_of_mem_tube
    C ho hv hc hs z (by unfold z; fun_prop)
    (fun x => realPlusIEpsEta_mem_tubeDomain C hc x η hη ε hε)
  have hb (k n : ℕ) : ∃ (B : ℝ) (N : ℕ), 0 < B ∧ ∀ x,
      SchwartzMap.seminorm ℝ k n (g x) ≤ B * (1 + ‖x‖) ^ N := by
    simpa only [g, z, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul] using
      multiDimPsiZExt_fixedImaginary_seminorm_bound C ho hv hc hs (hc η hη ε hε) k n
  refine ext_inner_left ℂ fun u => ?_
  obtain ⟨Ψ, hΨ, he⟩ := schwartz_clm_fubini_exchange ((innerSL ℂ u).comp T) g f hg hb
  have htest : Φ = Ψ := by
    apply SchwartzMap.ext
    intro ξ
    rw [hΦ, hΨ]
    exact (regularizedKernel_pointwise C ho hv hc hs η hη f ε hε ξ).symm
  rw [htest]
  refine he.trans (Eq.trans ?_ ((innerSL ℂ u).integral_comp_comm
    (value_integrable C ho hv hc hs T η hη f hf ε hε)))
  apply integral_congr_ae
  filter_upwards with x
  rw [map_smul, smul_eq_mul]
  exact mul_comm _ _

/-- On every ray in the tube, compactly smeared vectors converge in Hilbert
norm to the original distribution in the physics Fourier convention. -/
theorem value_boundary
    (hT : ∀ u : H, HasFourierSupportInDualCone C ((innerSL ℂ u).comp T))
    (η : Fin m → ℝ) (hη : η ∈ C)
    (f : SchwartzMap (Fin m → ℝ) ℂ) (hf : HasCompactSupport (⇑f)) :
    Tendsto (fun ε : ℝ => ∫ x : Fin m → ℝ, f x • value C ho hv hc hs T
      (fun i => (x i : ℂ) + (ε : ℂ) * (η i : ℂ) * Complex.I))
      (𝓝[>] 0) (𝓝 (T (physicsFourierFlatCLM f))) := by
  obtain ⟨g, Φ, hg, hΦ, hlim⟩ := exists_damping C η hη (physicsFourierFlatCLM f)
  have he : T g = T (physicsFourierFlatCLM f) :=
    ext_inner_left ℂ fun u => hasFourierSupportIn_eqOn (hT u) hg
  rw [← he]
  refine ((T.continuous.tendsto g).comp hlim).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact value_smear C ho hv hc hs T η hη f hf ε hε (Φ ε) (hΦ ε hε)

end StressTensor.IsingIII.OPE.Buffered.Tube
