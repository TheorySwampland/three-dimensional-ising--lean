module

public import StressTensor.Primary.Rotation.Fixed

/-! The rotation part of the first jet and the trace with its matching
gain vanish for arbitrary magnetic order. The mesh tends to zero at
each fixed physical width before that width is allowed to shrink. -/

@[expose] public section
noncomputable section
namespace StressTensor.Primary.Rotation

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Local StressTensor.Affine UniqueCFT.Observation UniqueCFT.Observation.Mixture
open scoped Topology RealInnerProductSpace

open StressTensor.Affine.Translation (Uncentered Small Along rawPair activeMask Active
  maskedScore maskedScore_l2 rawPair_integral magneticSample sampleScore constant_pair)
open StressTensor.Contact (physicalBox coarseSide_pos)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ γ C h : ℝ} {A : Tensor} {m : ℕ}
    {f : Fin m → RealTest} {U V : ℝ → Site → Ward.Variation}

def skew (i j : Fin 3) : Tensor := Matrix.single i j 1 - Matrix.single j i 1

def component (v : Fin 3 → RealTest) (i j : Fin 3) : RealTest :=
  (1/2:ℝ) • (partialTest j (v i) - partialTest i (v j))

theorem skew_transpose (i j : Fin 3) : (skew i j).transpose = -skew i j := by
  rw [skew, Matrix.transpose_sub, Matrix.transpose_single, Matrix.transpose_single,neg_sub]

theorem rotation_eq (v : Fin 3 → RealTest) (x : Point 2) :
    Ward.rotation v x =
      component v 0 1 x • skew 0 1 +
      component v 0 2 x • skew 0 2 +
      component v 1 2 x • skew 1 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Ward.rotation,Ward.gradient,strain,component,skew,Matrix.single_apply] <;> ring

theorem affine_smul (a : ℝ) (x : Site) (A : Tensor) (c : ℝ) :
    Ward.affine x (c • A) = c • anchored A 0 a x := by
  apply Prod.ext
  · funext y
    exact Matrix.smul_mulVec c A _
  funext y
  exact (smul_zero c).symm

theorem skew_small (hc : IsMagneticCFTLimit ν z μ R Δ) (hC : 1 ≤ C)
    (hh : 0 < h) (hu : h < 1) (f : Fin m → RealTest) (v : Fin 3 → RealTest) :
    Small ν z f C h (Ward.physical (Ward.rotation v)) := by
  have hs (i j : Fin 3) := small_mul (silent_small hc hC hh hu f
    (A := skew i j) (γ := 0) (Or.inl ⟨skew_transpose i j,rfl⟩)) (component v i j)
  have he : Ward.physical (Ward.rotation v) = fun a x =>
      component v 0 1 (latticePoint a x) • anchored (skew 0 1) 0 a x +
      component v 0 2 (latticePoint a x) • anchored (skew 0 2) 0 a x +
      component v 1 2 (latticePoint a x) • anchored (skew 1 2) 0 a x := by
    funext a x
    rw [Ward.physical,rotation_eq,Ward.affine_add,Ward.affine_add,
      affine_smul a,affine_smul a,affine_smul a]
  rw [he]
  exact small_add (small_add (hs 0 1) (hs 0 2)) (hs 1 2)

theorem dilation_small (hc : IsMagneticCFTLimit ν z μ R Δ) (hC : 1 ≤ C)
    (hh : 0 < h) (hu : h < 1) (f : Fin m → RealTest) (v : Fin 3 → RealTest) :
    Small ν z f C h (fun a => Ward.dilation a Δ v) := by
  let b := (1/3:ℝ) • divergence v
  have he : (fun a => Ward.dilation a Δ v) = fun a x =>
      b (latticePoint a x) • anchored 1 Δ a x := by
    funext a x
    have hb : b (latticePoint a x) = divergence v (latticePoint a x) / 3 := by
      rw [show b = _ from rfl,smul_apply,smul_eq_mul]
      ring
    rw [hb]
    rfl
  rw [he]
  exact small_mul (silent_small hc hC hh hu f (Or.inr ⟨rfl,rfl⟩)) b

theorem skew_limit (hc : IsMagneticCFTLimit ν z μ R Δ) (hC : 1 ≤ C)
    (hh : 0 < h) (hu : h < 1) (f : Fin m → RealTest) (v : Fin 3 → RealTest) :
    Tendsto (Ward.grid ν z f C (Ward.physical (Ward.rotation v)) h) (𝓝[>] 0) (𝓝 0) :=
  Small.grid hc hC hh hu (skew_small hc hC hh hu _ v) (skew_small hc hC hh hu f v)

theorem dilation_limit (hc : IsMagneticCFTLimit ν z μ R Δ) (hC : 1 ≤ C)
    (hh : 0 < h) (hu : h < 1) (f : Fin m → RealTest) (v : Fin 3 → RealTest) :
    Tendsto (Ward.grid ν z f C (fun a => Ward.dilation a Δ v) h) (𝓝[>] 0) (𝓝 0) :=
  Small.grid hc hC hh hu (dilation_small hc hC hh hu _ v) (dilation_small hc hC hh hu f v)

theorem skew_vanishes (hc : IsMagneticCFTLimit ν z μ R Δ) (hC : 1 ≤ C)
    (f : Fin m → RealTest) (v : Fin 3 → RealTest) :
    Ward.Vanishes (Ward.grid ν z f C (Ward.physical (Ward.rotation v))) := by
  apply Ward.Vanishes.fixed
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with h hh
  exact skew_limit hc hC hh.1 hh.2 f v

theorem dilation_vanishes (hc : IsMagneticCFTLimit ν z μ R Δ) (hC : 1 ≤ C)
    (f : Fin m → RealTest) (v : Fin 3 → RealTest) :
    Ward.Vanishes (Ward.grid ν z f C (fun a => Ward.dilation a Δ v)) := by
  apply Ward.Vanishes.fixed
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with h hh
  exact dilation_limit hc hC hh.1 hh.2 f v

end StressTensor.Primary.Rotation
end
