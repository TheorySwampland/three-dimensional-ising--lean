module

public import StressTensor.IsingIII.RadialSpin.Intrinsic.Cubic
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Total.Main
public import StressTensor.IsingIII.QuarterTurn.Main
public import StressTensor.IsingIII.OPE.Buffered.Magnetic.Dilation.Vector
import StressTensor.IsingIII.RadialSpin.Intrinsic.Motion.Main

/-! Rescaling an undamped vacuum vector and pairing with the exterior
probes. Only the physical dilation and the graph at the original scale
enter the computation. The magnetic dilation weights cancel exactly. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open Filter QFTInfra.Foundation UniqueCFT UniqueCFT.Radial UniqueCFT.GNS.Spectrum
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.OPE.Buffered
open scoped Topology InnerProductSpace ComplexConjugate

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)

local notation "limitLaw" => IsFullScalingLimit.isSubsequentialScalingLimit (Probe.full h p) ha
local notation "scaleLaw" => Probe.scale h p

/-- Physical contraction with the dimension-three normalization. -/
def contract (ξ : GNS.space R) (r : ℝ) : GNS.space R :=
  (r ^ 3)⁻¹ • Diamond.dilationUnitary h.2.1.reconstruction h.2.2.1.1 r ξ

variable {ξ : GNS.space R} {r : ℝ} {n : ℕ} {Y : Config 2 n}

private theorem mirror_scaled (c : ℝ) (x : Point 2) :
    Wick.timeMirror.motion (c • x) = c • Wick.timeMirror.motion x := by
  ext i
  fin_cases i <;> simp [Radial.Chart.mirror_apply]

theorem contract_pair (hY : Y ∈ box n) (ξ : GNS.space R) (hr : 0 < r) :
    ⟪Magnetic.vector h (fun i => Wick.timeMirror.motion (Y i)), contract h ξ r⟫_ℂ =
      (((r ^ 3)⁻¹ : ℝ) : ℂ) * ((((r ^ Δ) ^ n)⁻¹ : ℝ) : ℂ) *
        ⟪Magnetic.vector h (fun i => Wick.timeMirror.motion (r⁻¹ • Y i)), ξ⟫_ℂ := by
  have ho : Magnetic.Ordered (fun i => Wick.timeMirror.motion (Y i)) := by
    simpa only [Magnetic.Ordered, inv_one, one_smul] using box_timeMirror hY one_pos
  let U := Diamond.dilationUnitary h.2.1.reconstruction h.2.2.1.1 r
  rw [contract, ← Complex.coe_smul, inner_smul_right,
    ← U.symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply,
    Magnetic.dilation_symm_vector h hr ho, ← Complex.coe_smul, inner_smul_left,
    Complex.conj_ofReal, mul_assoc]
  simp only [mirror_scaled]

private theorem embed_weight {μ : FieldLaw} (v : Space μ) (x : Sphere μ) (c : ℝ) :
    ⟪embed (c • v), x⟫_ℂ = (c : ℂ) * ⟪embed v, x⟫_ℂ := by
  rw [embed_pair, embed_pair, real_inner_smul_left v (re x) c, real_inner_smul_left v (im x) c,
    Complex.ofReal_mul, Complex.ofReal_mul, mul_add, mul_left_comm _ Complex.I]

/-- An identity for every exterior word, without commuting unbounded
operators or imposing a conformal law on the contracted vector. -/
theorem cubic_exterior {x : Sphere (Probe.law η p)}
    (hg : QuarterTurn.E R (DoubleCone.Vh h ξ) (toPhysical h p ha x))
    (hY : Y ∈ box n) (hr : 0 < r) (hr' : r ≤ 1) :
    ⟪embed (exterior h p ha Y), cubic scaleLaw x r⟫_ℂ =
      ⟪Magnetic.vector h (fun i => Wick.timeMirror.motion (Y i)), contract h ξ r⟫_ℂ := by
  have hn : (((r^Δ)^n : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero n (Real.rpow_pos_of_pos hr _).ne')
  rw [cubic_pair limitLaw (Probe.conformal h p), contract_pair h hY ξ hr,
    ← QuarterTurn.pairing_exterior h p ha hg hY hr hr',
    exterior_scale h p ha (box_injective hY) (box_radius hY) hr hr', embed_weight,
    Complex.ofReal_inv ((r^Δ)^n), mul_assoc, inv_mul_cancel_left₀ hn]

/-- If the scaled window is also in the graph, its image is the
exact cubic contraction, in the full Hilbert norm. -/
theorem contraction_eq {x y : Sphere (Probe.law η p)}
    (hg : QuarterTurn.E R (DoubleCone.Vh h ξ) (toPhysical h p ha x))
    (hr : 0 < r) (hr' : r ≤ 1)
    (hy : QuarterTurn.E R (DoubleCone.Vh h (contract h ξ r)) (toPhysical h p ha y)) :
    y = cubic scaleLaw x r := by
  apply detect (outer h p ha) (total h p ha)
  rintro ⟨n, Y, hY⟩
  exact (QuarterTurn.pairing_exterior_one h p ha hy hY).trans
    (cubic_exterior h p ha hg hY hr hr').symm

end StressTensor.IsingIII.RadialSpin.Intrinsic
end
