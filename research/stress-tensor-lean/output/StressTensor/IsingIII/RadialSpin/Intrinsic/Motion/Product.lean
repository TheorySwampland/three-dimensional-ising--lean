module

public import StressTensor.IsingIII.RadialSpin.Intrinsic.Exterior.Basic
import StressTensor.IsingIII.RadialSpin.Odd.Flow.Move
import StressTensor.Shear.Matrix.Scale

/-! Exact changes of variables for finite magnetic products, before
projecting to the sphere. The original magnetic unit is kept at each leg. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open Filter MeasureTheory UniqueCFT.Radial QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open Odd.Density
open Shear.Element (point point_reflect)

variable {ν : CriticalState} {a : ℕ → ℝ} {Δ : ℝ} {n : ℕ}

theorem reflect_magneticProduct {μ : FieldLaw} {p : NormalizationTest}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)
    {u : Space μ} (hu : Mode hs Δ u) (hi : ∀ v, reflect hμ v u = u)
    (v : Point 2) (Y : Config 2 n) (s : ℝ) :
    reflectLp hμ v (magneticProduct hμ hs u hu Y s) =
      magneticProduct hμ hs u hu (fun i => (mirror v).motion (Y i)) s := by
  have he : ∀ᵐ ω ∂μ.toMeasure, ∀ i, point hμ hs u (Y i) s ((mirror v).sample ω) =
      point hμ hs u ((mirror v).motion (Y i)) s ω := by
    refine ae_all_iff.mpr fun i => ?_
    refine (reflectLp_ae hμ v (point hμ hs u (Y i) s)).symm.trans ?_
    rw [point_reflect hμ hs hi]
  apply Lp.ext
  refine ((reflectLp_ae hμ v _).trans (((mirror v).preserving hμ).quasiMeasurePreserving.ae_eq_comp
    (magneticProduct_ae hμ hs hu Y s))).trans ?_
  refine EventuallyEq.trans ?_ (magneticProduct_ae hμ hs hu
    (fun i => (mirror v).motion (Y i)) s).symm
  filter_upwards [he] with ω hω
  exact Finset.prod_congr rfl fun i _ => hω i

variable {z : ℝ → NormalizationFactor} {η : FieldLaw} {R : WightmanFamily 2}
    (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)
    {r s : ℝ}

/-- Dilation of centers and support radii by the same reciprocal factor. -/
theorem exteriorProduct_scale (Y : Config 2 n) (hr : 0 < r) (hs : 0 < s) :
    exteriorProduct h p ha (fun i => r⁻¹ • Y i) (r⁻¹ * s) =
      (r^Δ)^n • move (Probe.scale h p) (Real.log r) (exteriorProduct h p ha Y s) := by
  have hμ := (Probe.full h p).isSubsequentialScalingLimit ha
  have hm := (Odd.magnet_facts h p ha).2.2.1
  rw [exteriorProduct, exteriorProduct, map_smul,
    Odd.move_magneticProduct hμ (Probe.scale h p) hm Y (Real.log r) hs,
    Real.exp_neg, Real.exp_log hr, Real.inv_rpow hr.le, inv_pow,
    smul_comm ((r^Δ)^n) ((Joint.probeScale η p)^n),
    smul_inv_smul₀ (pow_ne_zero n (Real.rpow_pos_of_pos hr Δ).ne')]

theorem exteriorProduct_reflect (Y : Config 2 n) (v : Point 2) (s : ℝ) :
    exteriorProduct h p ha (fun i => (mirror v).motion (Y i)) s =
      reflectLp ((Probe.full h p).isSubsequentialScalingLimit ha) v
        (exteriorProduct h p ha Y s) := by
  rw [exteriorProduct, exteriorProduct, map_smul,
    reflect_magneticProduct _ _ _ (Odd.magnet_facts h p ha).2.1]

end StressTensor.IsingIII.RadialSpin.Intrinsic
end
