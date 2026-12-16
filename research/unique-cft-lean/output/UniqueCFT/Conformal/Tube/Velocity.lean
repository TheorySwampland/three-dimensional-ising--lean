module

public import UniqueCFT.Conformal.Tube.Derivative
public import UniqueCFT.Conformal.Diamond.RealTime

/-! The holomorphic Ward operator and its transpose on joint Schwartz
tests. Coefficients are multiplied before the real test derivative is
taken, so that its divergence is included exactly once. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Tube

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom
open scoped Topology

variable {n : ℕ} {F : ComplexConfig 2 n → ℂ} {w : Test 2 n →ₗ[ℂ] ℂ}

/-- Holomorphic extension of the real-time vector at one insertion. -/
def velocity (z : Fin 3 → ℂ) (j : Fin 3) :=
  if j = 0 then (1/2 : ℂ) * (z 0 * z 0 + z 1 * z 1 + z 2 * z 2) else z 0 * z j

/-- Multiply a joint Schwartz test by the selected velocity component. -/
def velocityTest (i : Fin n) (j : Fin 3) (f : Test 2 n) : Test 2 n :=
  if j = 0 then (1/2 : ℂ) • (coord i 0 (coord i 0 f) +
    coord i 1 (coord i 1 f) + coord i 2 (coord i 2 f)) else coord i j (coord i 0 f)

/-- The transpose on one label, including its scalar weight. -/
def transpose (Δ : ℝ) (i : Fin n) (f : Test 2 n) : Test 2 n :=
  (Δ : ℂ) • coord i 0 f - ∑ j, testDeriv i j (velocityTest i j f)

/-- A single insertion of the holomorphic Ward differential operator. -/
def component (Δ : ℝ) (F : ComplexConfig 2 n → ℂ) (i : Fin n) (z : ComplexConfig 2 n) :=
  (Δ : ℂ) * (z i 0 * F z) + ∑ j, velocity (z i) j * tubePartial i j F z

/-- The diagonal holomorphic Ward differential operator. -/
def residual (Δ : ℝ) (F : ComplexConfig 2 n → ℂ) (z : ComplexConfig 2 n) :=
  ∑ i, component Δ F i z

theorem velocityTest_apply (i : Fin n) (j : Fin 3) (f : Test 2 n) (x : Config 2 n) :
    velocityTest i j f x = (Diamond.realTimeVector (x i) j : ℂ) * f x := by
  cases j using Fin.cases with
  | zero =>
    simp only [velocityTest, ite_true, smul_apply, smul_eq_mul,
      add_apply, coord_apply, Diamond.realTimeVector_zero]
    push_cast
    ring
  | succ j =>
    simp only [velocityTest, Fin.succ_ne_zero, ite_false, coord_apply, Diamond.realTimeVector_succ,
      Complex.ofReal_mul]
    ring

/-- Finite sums commute with compact boundary values. -/
theorem boundary_sum {ι : Type*} [Fintype ι] {G : ι → ComplexConfig 2 n → ℂ}
    {v : ι → Test 2 n → ℂ} (h : ∀ i, Boundary (G i) (v i)) :
    Boundary (fun z => ∑ i, G i z) (fun f => ∑ i, v i f) := by
  have hd : DifferentiableOn ℂ (fun z => ∑ i, G i z) (forwardTube 2 n) := by
    rw [show (fun z => ∑ i, G i z) = ∑ i, G i from by funext; rw [Finset.sum_apply]]
    exact DifferentiableOn.sum fun i _ => (h i).holo
  refine ⟨hd, fun f hf η hη => ?_⟩
  refine (tendsto_finsetSum _ (fun i _ => (h i).limit f hf η hη)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simp_rw [Finset.sum_mul]
  exact (integral_finsetSum _ fun i _ =>
    IsingI.integrable_approach_compact (h i).holo hη hε hf).symm

/-- Coordinate multiplication twice gives the correct quadratic
coefficient on the compact-test boundary. -/
theorem Boundary.weight (h : Boundary F w) (i : Fin n) (j : Fin 3) :
    Boundary (fun z => velocity (z i) j * F z) (fun f => w (velocityTest i j f)) := by
  by_cases hj : j = 0
  · subst j
    have hs := ((((h.coordinate i 0).coordinate i 0).add
      ((h.coordinate i 1).coordinate i 1)).add
      ((h.coordinate i 2).coordinate i 2)).const_mul (1/2)
    simpa only [velocity, velocityTest, ite_true, map_smul, map_add, smul_eq_mul,
      mul_assoc, add_mul] using hs
  · simpa only [velocity, velocityTest, hj, ite_false, mul_assoc] using
      (h.coordinate i j).coordinate i 0

private def derivativeFunctional (w : Test 2 n →ₗ[ℂ] ℂ) (i : Fin n) (j : Fin 3) :
    Test 2 n →ₗ[ℂ] ℂ :=
  -(w.comp ((SchwartzMap.evalCLM ℂ _ _ (basis i j)).comp
    (SchwartzMap.fderivCLM ℂ _ _)).toLinearMap)

/-- Each insertion has precisely its formal-transpose boundary value. -/
theorem Boundary.at_label (h : Boundary F w) (Δ : ℝ) (i : Fin n) :
    Boundary (component Δ F i) (fun f => w (transpose Δ i f)) := by
  have hd (j) : Boundary (tubePartial i j F) (derivativeFunctional w i j) :=
    h.differentiate i j
  have hv (j : Fin 3) : Boundary (fun z => velocity (z i) j * tubePartial i j F z)
      (fun f => -w (testDeriv i j (velocityTest i j f))) := (hd j).weight i j
  have hm := ((h.coordinate i 0).const_mul Δ).add (boundary_sum hv)
  unfold component transpose
  simpa only [map_add, map_neg, map_sum, map_smul, smul_eq_mul,
    Finset.sum_neg_distrib, sub_eq_add_neg] using hm

/-- The distributional boundary of the diagonal generator is the sum of
the original distributions evaluated on the transposed test variations. -/
theorem Boundary.residual (h : Boundary F w) (Δ : ℝ) :
    Boundary (residual Δ F) (fun f => ∑ i, w (transpose Δ i f)) :=
  boundary_sum (fun i => h.at_label Δ i)

end UniqueCFT.Tube
end
