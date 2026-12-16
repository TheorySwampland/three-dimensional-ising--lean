module

public import UniqueCFT.Conformal.Tube.Boundary
import OSReconstruction.SCV.IdentityTheorem
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Coordinate derivatives approach the distributional derivative on real
compact tests. The integration by parts is performed on a fixed interior
slice. No estimate on derivatives near the boundary is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Tube

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom
open scoped Topology

variable {n : ℕ} {F : ComplexConfig 2 n → ℂ} {w : Test 2 n → ℂ}

/-- Complex coordinate derivative of a holomorphic continuation. -/
def tubePartial (i : Fin n) (j : Fin 3) (F : ComplexConfig 2 n → ℂ) (z : ComplexConfig 2 n) :=
  fderiv ℂ F z (cbasis i j)

theorem partial_holo (hF : DifferentiableOn ℂ F (forwardTube 2 n)) (i : Fin n) (j : Fin 3) :
    DifferentiableOn ℂ (tubePartial i j F) (forwardTube 2 n) := by
  intro z hz
  have ha := analyticAt_of_differentiableOn_product (isOpen_tube n) hF hz
  exact (ha.fderiv.differentiableAt.clm_apply (differentiableAt_const (cbasis i j))).differentiableWithinAt

private def complexify (n : ℕ) : Config 2 n →L[ℝ] ComplexConfig 2 n :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    Complex.ofRealCLM.comp ((ContinuousLinearMap.proj j : Point 2 →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj i : Config 2 n →L[ℝ] Point 2))

private theorem slice_deriv (hF : DifferentiableOn ℂ F (forwardTube 2 n))
    {η : Config 2 n} (hη : ForwardDirection η) {ε : ℝ} (hε : 0 < ε) (x : Config 2 n) :
    HasFDerivAt (fun y => F (approach y η ε))
      (((fderiv ℂ F (approach x η ε)).restrictScalars ℝ).comp (complexify n)) x := by
  have hx : HasFDerivAt (fun y => approach y η ε) (complexify n) x :=
    (complexify n).hasFDerivAt.add_const (fun i j => (ε : ℂ) * (η i j : ℂ) * Complex.I)
  have hd := hF.differentiableAt
    ((isOpen_tube n).mem_nhds (IsingI.approach_mem_forwardTube hη hε x))
  exact (hd.hasFDerivAt.restrictScalars ℝ).comp x hx

/-- On an interior horizontal slice complex partial differentiation
agrees with differentiation in the corresponding real coordinate. -/
theorem slice_partial (hF : DifferentiableOn ℂ F (forwardTube 2 n))
    {η : Config 2 n} (hη : ForwardDirection η) {ε : ℝ} (hε : 0 < ε)
    (i : Fin n) (j : Fin 3) (x : Config 2 n) :
    fderiv ℝ (fun y => F (approach y η ε)) x (basis i j) = tubePartial i j F (approach x η ε) := by
  have he : complexify n (basis i j) = cbasis i j := by
    funext k l
    change ((basis i j k l : ℝ) : ℂ) = cbasis i j k l
    simp [basis, cbasis, Pi.single_apply, ite_apply, apply_ite Complex.ofReal]
  rw [(slice_deriv hF hη hε x).fderiv, ContinuousLinearMap.comp_apply, he]
  rfl

/-- Compact support permits the derivative to move to the test. -/
theorem Boundary.differentiate (h : Boundary F w) (i : Fin n) (j : Fin 3) :
    Boundary (tubePartial i j F) (fun f => -w (testDeriv i j f)) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (Config 2 n)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin n => (volume : Measure (Point 2)))
  have hd := partial_holo h.holo i j
  refine ⟨hd, fun f hf η hη => ?_⟩
  have hc : HasCompactSupport (testDeriv i j f : Config 2 n → ℂ) := hf.fderiv_apply ℝ (basis i j)
  refine (h.limit _ hc η hη).neg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ε := hε
  have hi : Integrable (fun x => fderiv ℝ (fun y => F (approach y η ε)) x (basis i j) * f x) := by
    simp_rw [slice_partial h.holo hη hε']
    exact IsingI.integrable_approach_compact hd hη hε' hf
  have hk := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun x => F (approach x η ε)) (g := (f : Config 2 n → ℂ)) (v := basis i j)
    hi (IsingI.integrable_approach_compact h.holo hη hε' hc)
    (IsingI.integrable_approach_compact h.holo hη hε' hf)
    (fun x _ => (slice_deriv h.holo hη hε' x).differentiableAt)
    (fun _ _ => f.differentiableAt)
  simp_rw [slice_partial h.holo hη hε'] at hk
  exact neg_eq_iff_eq_neg.mpr hk

end UniqueCFT.Tube
end
