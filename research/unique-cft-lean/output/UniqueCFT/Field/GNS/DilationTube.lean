module

public import UniqueCFT.Field.GNS.DilationTest
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! A positive dilation preserves the forward tube. The same rescaled
holomorphic kernel has the expected Wightman boundary value and
Schwinger pairing, including the volume factor in all variables. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.Foundation.Tube
open QFTInfra.WickRotationReconstruction QFTInfra.WightmanAxiom
open QFTInfra.OsterwalderSchraderAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open MeasureTheory Filter
open scoped Topology

variable {n : ℕ} {r Δ : ℝ}

private theorem future_smul (hr : 0 < r) {x : Point 2} (h : x ∈ openFutureCone 2) :
    r • x ∈ openFutureCone 2 := by
  refine ⟨mul_pos hr h.1, ?_⟩
  have he : square (r • x) = r * (r * square x) := by
    rw [square, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, square]
    rfl
  rw [he]
  exact mul_neg_of_pos_of_neg hr (mul_neg_of_pos_of_neg hr h.2)

theorem forward_smul (hr : 0 < r) {y : Config 2 n} (h : ForwardDirection y) :
    ForwardDirection (r • y) := by
  intro k
  have hv := h k
  dsimp only [Pi.smul_apply] at hv ⊢
  split <;> rename_i hk
  · rw [ite_eq_left hk] at hv
    simpa only [sub_zero] using future_smul hr hv
  · rw [ite_eq_right hk] at hv
    rw [← smul_sub]
    exact future_smul hr hv

theorem tube_smul (hr : 0 < r) {z : ComplexConfig 2 n} (h : z ∈ forwardTube 2 n) :
    r • z ∈ forwardTube 2 n := by
  change ForwardDirection (fun i j => ((r • z) i j).im)
  have he : (fun i j => ((r • z) i j).im) = r • (fun i j => (z i j).im) := by
    funext i j
    simp [Complex.real_smul]
  rw [he]
  exact forward_smul hr h

/-- The normalization of a rescaled analytic kernel, including the
change of variables for the test. -/
def scaleKernel (Δ r : ℝ) (F : ComplexConfig 2 n → ℂ) (z : ComplexConfig 2 n) : ℂ :=
  jointWeight Δ r n * ((r ^ Module.finrank ℝ (Config 2 n) : ℝ) : ℂ)⁻¹ * F (r⁻¹ • z)

private theorem integral_scaleKernel (hr : 0 < r) (F : ComplexConfig 2 n → ℂ)
    {T S : Config 2 n → ComplexConfig 2 n} (he : ∀ x, r⁻¹ • T x = S (r⁻¹ • x))
    (f : Test 2 n) :
    (∫ x, scaleKernel Δ r F (T x) * f x) =
      jointWeight Δ r n * ∫ y, F (S y) * jointDilation n r hr f y := by
  let : Measure.IsAddHaarMeasure (volume : Measure (Config 2 n)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin n => (volume : Measure (Point 2)))
  let g := fun y => F (S y) * jointDilation n r hr f y
  have h (x : Config 2 n) : F (r⁻¹ • T x) * f x = g (r⁻¹ • x) := by
    rw [he]
    simp only [g, jointDilation_apply, smul_inv_smul₀ hr.ne']
  have hp : ((r ^ Module.finrank ℝ (Config 2 n) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_pos hr _).ne'
  simp only [scaleKernel, mul_assoc, h, integral_const_mul]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume g hr.le, Complex.real_smul,
    inv_mul_cancel_left₀ hp]

variable {F : ComplexConfig 2 n → ℂ}

theorem differentiableOn_scaleKernel (hr : 0 < r)
    (hf : DifferentiableOn ℂ F (forwardTube 2 n)) :
    DifferentiableOn ℂ (scaleKernel Δ r F) (forwardTube 2 n) := by
  have hd : Differentiable ℂ (fun z : ComplexConfig 2 n => r⁻¹ • z) :=
    by
      simp_rw [← Complex.coe_smul]
      fun_prop
  exact (hf.comp hd.differentiableOn (fun _ hz => tube_smul (inv_pos.mpr hr) hz)).const_mul _

theorem boundary_scaleKernel (hr : 0 < r) {w : Test 2 n → ℂ} (hb : HasBoundaryValue F w) :
    HasBoundaryValue (scaleKernel Δ r F) (fun f => jointWeight Δ r n * w (jointDilation n r hr f)) := by
  intro f η hη
  have h (ε : ℝ) (x : Config 2 n) :
      r⁻¹ • approach x η ε = approach (r⁻¹ • x) (r⁻¹ • η) ε := by
    funext i j
    simp only [approach, Pi.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul]
    ring
  refine ((hb (jointDilation n r hr f) _ (forward_smul (inv_pos.mpr hr) hη)).const_mul
    (jointWeight Δ r n)).congr fun ε => ?_
  exact (integral_scaleKernel hr F (T := fun x => approach x η ε)
    (S := fun y => approach y (r⁻¹ • η) ε) (h ε) f).symm

variable {μ : FieldLaw} {E : OS 2 E2.InteriorPositiveTime E4.Schwartz} {R : WightmanFamily 2}

theorem scaled_wick_pair (he : IsSchwingerFamilyOf μ E) (hw : IsWickPair E.S R.W)
    (hs : IsScaleCovariant μ Δ) (hr : 0 < r) :
    IsWickPair E.S (fun n f => jointWeight Δ r n * R.W n (jointDilation n r hr f)) := by
  intro n
  obtain ⟨F, hf, hb, hv⟩ := hw n
  refine ⟨scaleKernel Δ r F, differentiableOn_scaleKernel hr hf, boundary_scaleKernel hr hb, ?_⟩
  intro f
  have h (x : Config 2 n) : r⁻¹ • wickRotate x = wickRotate (r⁻¹ • x) := by
    funext i j
    by_cases hj : j = 0 <;>
      simp [wickRotate, hj, Complex.real_smul]
    ring
  rw [integral_scaleKernel hr F (T := wickRotate) (S := wickRotate) h,
    ← schwinger_dilation hs hr he f, hv (flatDilation hr f)]
  rfl

/-- Uniqueness of the Wick partner transfers exact Euclidean scaling
to all real-time Wightman distributions of this same reconstruction. -/
theorem wightman_dilation (hR : IsWightmanReconstruction μ R)
    (hs : IsScaleCovariant μ Δ) (hr : 0 < r) (f : Test 2 n) :
    jointWeight Δ r n * R.W n (jointDilation n r hr f) = R.W n f := by
  obtain ⟨_, E, he, hw, _, hu, _⟩ := hR
  exact congrFun (congrFun (hu _ (scaled_wick_pair he hw hs hr)) n) f

end UniqueCFT.GNS
end
