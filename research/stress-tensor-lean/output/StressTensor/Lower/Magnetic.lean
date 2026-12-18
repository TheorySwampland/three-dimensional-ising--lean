module

public import StressTensor.Lower.Response
import StressTensor.Magnetic
import UniqueCFT.Lattice.TwoPoint.Full
import UniqueCFT.Field.Similarity
import UniqueCFT.Field.TwoPointGeometry

/-! Inputs for the shear lower bound in either of the magnetic field
units used by the existing proofs. The normalized witness supplies the
unit coefficient. Variance-normalized limits supply a positive one. -/

@[expose] public section
noncomputable section
namespace StressTensor.Lower

open UniqueCFT QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

structure Magnetic (μ : FieldLaw) (Δ : ℝ) : Prop where
  scale : IsScaleCovariant μ Δ
  positive : 0 < Δ
  power : ∃ (K : CorrelationKernel) (b : ℝ), RepresentsSeparatedMoments μ K ∧
    PairPower K Δ b ∧ 0 < b

variable {ν : CriticalState} {μ : FieldLaw} {Δ : ℝ}

theorem Magnetic.of_witness {z : ℝ → NormalizationFactor} {W : WightmanFamily 2}
    (h : IsMagneticCFTLimit ν z μ W Δ) : Magnetic μ Δ := by
  obtain ⟨K, hK, _, hu⟩ := h.2.2.1.2
  have hΔ := (StressTensor.dimension_bounds h.1.1 h.2.1.nonzero h.2.2.1).1
  exact ⟨h.2.2.1.1, by linarith, K, 1, hK, fun x y hxy => by rw [hu x y hxy, mul_one],
    one_pos⟩

theorem Magnetic.of_tangent {p : NormalizationTest} {a : ℕ → ℝ}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ) :
    Magnetic μ Δ := by
  obtain ⟨hs, K, hK, _⟩ := hcf
  have hΔ := (TwoPoint.strict_dimension_bounds (ν := ν) hμ hs hK).1
  have h1 : radius axis = 1 := TwoPoint.radius_axis one_pos
  have hn : axis ≠ 0 := by intro h; simp [h, radius] at h1
  have hh := (similarity_covariant (ν := ν) hμ hs hK).two_point_formula h1
  have h0 : radius (0 - axis) = 1 := by simpa only [radius, zero_sub, Pi.neg_apply,
    neg_sq] using h1
  have he := hh 0 axis hn.symm
  rw [h0, Real.one_rpow, one_mul] at he
  refine ⟨hs, by linarith, K, K 2 ![axis, 0], hK, hh, ?_⟩
  rw [← he]
  exact TwoPoint.radial_pos (ν := ν) hμ hK zero_lt_one

theorem Magnetic.products (h : Magnetic μ Δ) : IntegrableFieldProducts μ := by
  obtain ⟨_, _, ⟨_, hm, _⟩, _⟩ := h.power
  exact fun n f => (hm n f).1

theorem Magnetic.response_pos (h : Magnetic μ Δ) {R : ℝ} {f g : RealTest}
    (hfg : Pair R f g) {v : Fin 3 → RealTest} (hv : Velocity R v) (w : ℝ) :
    0 < Ward.response μ w v ![f, g] := by
  obtain ⟨_, _, hK, hk, hb⟩ := h.power
  exact hfg.response_pos hK hk h.positive hb hv w

end StressTensor.Lower
end
