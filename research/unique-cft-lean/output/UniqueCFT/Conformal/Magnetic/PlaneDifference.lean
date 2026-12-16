module

public import UniqueCFT.Conformal.Magnetic.Symmetry
public import UniqueCFT.Conformal.Magnetic.TraceBound
public import UniqueCFT.Conformal.Transfer.RealityNet
public import UniqueCFT.Conformal.Domain.PlanarNet
public import UniqueCFT.Analysis.Stencil.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Actual magnetic normalization and the transfer from the Wightman
representation to the time-zero field record. The real part of an
operator is taken only after the unitary change of representation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Magnetic

open Filter Coupling Entropy.Planar GNS.Spectrum.Wick StripWindow.Interior
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {μ : FieldLaw} {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {R : WightmanFamily 2} {K : CorrelationKernel}

theorem radial_control (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) :
    Stencil.PowerControl (fun t => Real.sqrt (radial K t)) := by
  obtain ⟨D, hD, hh⟩ := Diamond.Domain.Magnetic.Plane.exists_radial_control hμ hK
  have hp := TwoPoint.radial_pos hμ hK zero_lt_one
  refine ⟨Real.sqrt (radial K 1 * D), 3/4, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1))] with t (ht : 0 < t) (hu : t ≤ 1)
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  have hl := hh 1 t t one_pos ht (by linarith) le_rfl
  rw [Diamond.Domain.Magnetic.Plane.traceCost, Real.one_rpow, one_mul] at hl
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (radial_nonneg hμ hK ht), mul_pow, Real.sq_sqrt (by positivity),
    ← Real.rpow_mul_natCast ht.le, show -(3/4 : ℝ) * ((2 : ℕ) : ℝ) = -2 * (3/4 : ℝ) by norm_num]
  exact (le_abs_self _).trans hl

variable {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}
    {D : Records μ} {V : ℝ → Set ℂ} {g : ℝ → ℝ} {Y : ℝ → GNS.space R} {ε : ℝ}

theorem BoundedDerivative.to_plane
    (h : BoundedDerivative (GNS.vacuum R) (fun t => planeReading hμ hR D (V t)) g Y ε) :
    BoundedDerivative (vacuum globalGerm μ.toMeasure) (fun t => D.net (V t)) g
      (fun t => identification hμ hR (Y t)) ε :=
  h.transport (identification hμ hR) (identification_vacuum hμ hR)
    (Eventually.of_forall fun _ => (represent_le _).mpr le_rfl)

theorem BoundedDerivative.real_plane
    (h : BoundedDerivative (GNS.vacuum R) (fun t => planeReading hμ hR D (V t)) g Y ε)
    (hy : ∀ᶠ t : ℝ in 𝓝[>] 0, (planeConjugation μ).act (identification hμ hR (Y t)) =
      identification hμ hR (Y t)) :
    RealBoundedDerivative (vacuum globalGerm μ.toMeasure) (fun t => D.net (V t)) g
      (fun t => identification hμ hR (Y t)) ε (planeConjugation μ) :=
  (h.to_plane (ν := ν)).real (planeConjugation_vacuum μ)
    (Eventually.of_forall fun _ _ ha => planeConjugation_mem D ha) hy

end UniqueCFT.Magnetic
end
