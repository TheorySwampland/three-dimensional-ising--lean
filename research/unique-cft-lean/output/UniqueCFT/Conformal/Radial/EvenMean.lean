module

public import UniqueCFT.Conformal.Radial.ParityMotion
public import UniqueCFT.Analysis.Signed.Convergence
public import UniqueCFT.Analysis.Signed.Map
import Mathlib.Tactic.Linarith

/-! Centering identities for radial eigenvectors. They need only
dilation covariance and invariance of the law under the parity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open Coupling MeasureTheory Filter Signed QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} {x : Space μ} {hs : IsScaleCovariant μ Δ}

def vacuum (μ : FieldLaw) : Space μ := by
  have h (V : Set (Point 2)) : Lp.const 2 μ.toMeasure (1:ℝ) ∈ localSpace μ V :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr
      (aestronglyMeasurable_const.congr (Lp.coeFn_const 2 μ.toMeasure (1:ℝ)).symm)
  exact ⟨_,h _,h _⟩

theorem mean_vacuum (x : Space μ) :
    (∫ ω, x.val ω ∂μ.toMeasure) = ⟪x,vacuum μ⟫ := integral_vector _

theorem move_lifted (hs : IsScaleCovariant μ Δ) (t : ℝ) (z : Ambient μ) :
    Lifted (sample Δ t) μ.toMeasure μ.toMeasure (move hs t z) z :=
  ⟨(Lp.memLp z).aestronglyMeasurable,move_ae hs t z⟩

theorem mean_move (hs : IsScaleCovariant μ Δ) (t : ℝ) (z : Ambient μ) :
    (∫ ω, move hs t z ω ∂μ.toMeasure) = ∫ ω, z ω ∂μ.toMeasure :=
  (move_lifted hs t z).integral (sample_preserving hs t)

theorem size_move (hs : IsScaleCovariant μ Δ) (t : ℝ) (z : Ambient μ) :
    size μ.toMeasure (move hs t z) = size μ.toMeasure z :=
  (move_lifted hs t z).size_eq (sample_preserving hs t)

theorem mean_S (hs : IsScaleCovariant μ Δ) (t : ℝ) (x : Space μ) :
    (∫ ω, (S hs t x).val ω ∂μ.toMeasure) = ∫ ω, x.val ω ∂μ.toMeasure := by
  rw [mean_vacuum,S_inner,← mean_move hs t x.val,integral_vector]
  rfl

theorem sphere_smul_left (x y : Space μ) (b : ℝ) : ⟪b • x,y⟫ = b*⟪x,y⟫ :=
  real_inner_smul_left x y b

theorem Mode.mean_zero (hw : Mode hs d x) (hd : 0 < d) :
    (∫ ω, x.val ω ∂μ.toMeasure) = 0 := by
  have h := mean_S hs 1 x
  rw [mean_vacuum,mean_vacuum,hw _ zero_le_one,sphere_smul_left] at h
  have hn : Real.exp (-1*d) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hd])
  rw [mean_vacuum]
  exact (mul_eq_zero.mp (show (Real.exp (-1*d)-1)*⟪x,vacuum μ⟫ = 0 by
    rw [sub_mul,h,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr hn.ne)

theorem InversionOdd.mean_zero {hμ : IsSubsequentialScalingLimit ν p a μ}
    (ho : InversionOdd hμ x) : (∫ ω, x.val ω ∂μ.toMeasure) = 0 := by
  have hl : Lifted central.sample μ.toMeasure μ.toMeasure (invert hμ x).val x.val :=
    ⟨(Lp.memLp x.val).aestronglyMeasurable,invertLp_ae hμ _⟩
  have h := hl.integral (central.preserving hμ)
  rw [mean_vacuum,mean_vacuum,show invert hμ x = -x from ho,inner_neg_left] at h
  rw [mean_vacuum]
  linarith only [h]

end UniqueCFT.Radial
end
