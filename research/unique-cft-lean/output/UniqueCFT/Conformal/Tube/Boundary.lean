module

public import IsingI.Boundary
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import OSReconstruction.SCV.IdentityTheorem
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Holomorphic functions on the absolute forward tube with distributional
boundary values on compact tests. Coordinate multiplication and partial
differentiation preserve this class without any global growth hypothesis. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Tube

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom
open scoped Topology

variable {n : ℕ}

/-- A compact-test boundary value for a holomorphic tube function. -/
structure Boundary (F : ComplexConfig 2 n → ℂ) (w : Test 2 n → ℂ) : Prop where
  holo : DifferentiableOn ℂ F (forwardTube 2 n)
  limit : ∀ f : Test 2 n, HasCompactSupport (f : Config 2 n → ℂ) →
    ∀ η : Config 2 n, ForwardDirection η →
      Tendsto (fun ε : ℝ => ∫ x : Config 2 n, F (approach x η ε) * f x)
        (𝓝[>] 0) (𝓝 (w f))

/-- The basis vector of a single insertion and component. -/
def basis (i : Fin n) (j : Fin 3) : Config 2 n := Pi.single i (Pi.single j 1)

/-- Complex coordinate vector for the corresponding holomorphic derivative. -/
def cbasis (i : Fin n) (j : Fin 3) : ComplexConfig 2 n := Pi.single i (Pi.single j 1)

/-- Multiplication of the joint test by one coordinate. -/
def coord (i : Fin n) (j : Fin 3) (f : Test 2 n) : Test 2 n :=
  SchwartzMap.smulLeftCLM ℂ (fun x : Config 2 n => (x i j : ℂ)) f

theorem coord_apply (i : Fin n) (j : Fin 3) (f : Test 2 n) (x : Config 2 n) :
    coord i j f x = (x i j : ℂ) * f x := by
  have hg : Function.HasTemperateGrowth (fun x : Config 2 n => (x i j : ℂ)) :=
    (Complex.ofRealCLM.comp ((ContinuousLinearMap.proj j : Point 2 →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj i : Config 2 n →L[ℝ] Point 2))).hasTemperateGrowth
  rw [coord, SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul]

/-- Real coordinate derivative on a complex test. -/
def testDeriv (i : Fin n) (j : Fin 3) (f : Test 2 n) : Test 2 n :=
  SchwartzMap.evalCLM ℂ _ _ (basis i j) (SchwartzMap.fderivCLM ℂ _ _ f)

theorem testDeriv_apply (i : Fin n) (j : Fin 3) (f : Test 2 n) (x : Config 2 n) :
    testDeriv i j f x = fderiv ℝ f x (basis i j) := rfl

theorem isOpen_tube (n : ℕ) : IsOpen (forwardTube 2 n) := by
  rw [IsingI.forwardTube_eq, forwardTube_eq_imPreimage]
  exact (forwardConeAbs_isOpen 2 n).preimage
    (show Continuous (fun z : ComplexConfig 2 n => fun i j => (z i j).im) by fun_prop)

variable {F G : ComplexConfig 2 n → ℂ} {w v : Test 2 n → ℂ}

theorem Boundary.add (h : Boundary F w) (k : Boundary G v) :
    Boundary (fun z => F z + G z) (fun f => w f + v f) := by
  refine ⟨h.holo.add k.holo, fun f hf η hη => ?_⟩
  refine ((h.limit f hf η hη).add (k.limit f hf η hη)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simp only [add_mul]
  exact (integral_add (IsingI.integrable_approach_compact h.holo hη hε hf)
    (IsingI.integrable_approach_compact k.holo hη hε hf)).symm

theorem Boundary.const_mul (h : Boundary F w) (a : ℂ) :
    Boundary (fun z => a * F z) (fun f => a * w f) := by
  refine ⟨DifferentiableOn.mul (by fun_prop) h.holo, fun f hf η hη => ?_⟩
  simp_rw [mul_assoc, integral_const_mul]
  exact (h.limit f hf η hη).const_mul _

/-- Each factor of imaginary displacement produces an explicit vanishing
term in the compact-test boundary limit. -/
theorem Boundary.coordinate (h : Boundary F w) (i : Fin n) (j : Fin 3) :
    Boundary (fun z => z i j * F z) (fun f => w (coord i j f)) := by
  refine ⟨DifferentiableOn.mul (by fun_prop) h.holo, fun f hf η hη => ?_⟩
  have hc : HasCompactSupport (coord i j f : Config 2 n → ℂ) := by
    rw [show (coord i j f : Config 2 n → ℂ) = _ from funext (coord_apply i j f)]
    exact hf.mul_left
  have hz : Tendsto (fun ε : ℝ => (ε : ℂ) * (η i j : ℂ) * Complex.I)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Continuous (fun ε : ℝ => (ε : ℂ) * (η i j : ℂ) * Complex.I)
      by fun_prop).continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  have ht := (h.limit _ hc η hη).add (hz.mul (h.limit _ hf η hη))
  rw [zero_mul, add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [← integral_const_mul, ← integral_add
    (IsingI.integrable_approach_compact h.holo hη hε hc)
    ((IsingI.integrable_approach_compact h.holo hη hε hf).const_mul _)]
  apply integral_congr_ae
  filter_upwards with x
  rw [coord_apply]
  unfold approach
  ring

end UniqueCFT.Tube
end
