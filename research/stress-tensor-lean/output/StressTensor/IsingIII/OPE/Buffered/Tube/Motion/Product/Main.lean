module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Motion.Basic
public import UniqueCFT.Conformal.Tube.Boundary
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! On a product of real tests, the transpose of each holomorphic Ward
operator changes precisely one test. Each diagonal velocity derivative
contributes one copy of the geometric weight. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube.Motion

open QFTInfra.Foundation QFTModel.Ising3D UniqueCFT.Tube
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime

#check @Ward.velocity
#check @Ward.weight
#check @UniqueCFT.Tube.testDeriv_apply

/-- The ten fields are quadratic at most, so the trapezoidal rule for
the change of a diagonal component is exact. -/
private theorem velocity_change (k : Fin 10) (y : Point 2) (a : Fin 3) (t : ℝ) :
    Ward.velocity k (y + t • Pi.single a 1) a =
      Ward.velocity k y a + t * (Ward.weight k y +
        t * ((Ward.weight k (Pi.single a 1) - Ward.weight k 0) / 2)) := by
  fin_cases k <;> fin_cases a <;>
    simp [Ward.velocity, Ward.weight, Ward.special, Ward.pairing] <;> ring

/-- In every direction the infinitesimal diagonal expansion is the
weight, including for special conformal motions. -/
theorem velocity_diagonal (k : Fin 10) (y : Point 2) (a : Fin 3) :
    HasDerivAt (fun t : ℝ => Ward.velocity k (y + t • Pi.single a 1) a)
      (Ward.weight k y) 0 := by
  simp_rw [velocity_change]
  have ht := hasDerivAt_id' (0 : ℝ)
  simpa using (ht.mul ((ht.mul_const
    ((Ward.weight k (Pi.single a 1) - Ward.weight k 0) / 2)).const_add (Ward.weight k y))).const_add
      (Ward.velocity k y a)

variable {n : ℕ}

private def spectators (f : Fin n → RealTest) (x : Config 2 n) (i : Fin n) : ℂ :=
  ∏ j ∈ Finset.univ.erase i, (f j (x j) : ℂ)

private theorem product_at {u : Test 2 n} {f : Fin n → RealTest}
    (hu : ∀ x, u x = ∏ j, (f j (x j) : ℂ)) (x : Config 2 n) (i : Fin n) :
    u x = spectators f x i * f i (x i) := by
  rw [hu, spectators, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]

private theorem derivative_at {u : Test 2 n} {f : Fin n → RealTest}
    (hu : ∀ x, u x = ∏ j, (f j (x j) : ℂ)) (i : Fin n) (k : Fin 10)
    (V : Fin 3 → Test 2 n) (hv : ∀ a x, V a x = (Ward.velocity k (x i) a : ℂ) * u x)
    (x : Config 2 n) (a : Fin 3) :
    testDeriv i a (V a) x = (Ward.weight k (x i) : ℂ) * u x +
      (Ward.velocity k (x i) a : ℂ) *
        (spectators f x i * (fderiv ℝ (f i) (x i) (Pi.single a 1) : ℂ)) := by
  let γ := fun t : ℝ => x + t • basis i a
  let y := fun t : ℝ => x i + t • (Pi.single a (1 : ℝ) : Point 2)
  have hγ : HasDerivAt γ (basis i a) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (basis i a)).const_add x
  have hy : HasDerivAt y (Pi.single a 1) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const
      (Pi.single a (1 : ℝ) : Point 2)).const_add (x i)
  have h0 : γ 0 = x := by simp [γ]
  have hγi (t : ℝ) : γ t i = y t := by simp [γ, basis, y]
  have he (t : ℝ) : spectators f (γ t) i = spectators f x i := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [γ, basis, (Finset.mem_erase.mp hj).1]
  have htest := (V a).hasFDerivAt (γ 0) |>.comp_hasDerivAt 0 hγ
  rw [h0] at htest
  apply htest.unique
  have hline : (V a : Config 2 n → ℂ) ∘ γ = fun t =>
      (Ward.velocity k (y t) a : ℂ) * (spectators f x i * (f i (y t) : ℂ)) := by
    funext t
    rw [Function.comp_apply, hv, product_at hu _ i, he, hγi]
  rw [hline, product_at hu x i]
  have htest' := (f i).hasFDerivAt (y 0) |>.comp_hasDerivAt 0 hy
  have hletter := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 htest'
  have hspeed := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (velocity_diagonal k (x i) a)
  simpa only [Function.comp_def, y, zero_smul, add_zero, Complex.ofRealCLM_apply] using!
    hspeed.mul (hletter.const_mul (spectators f x i))

/-- The divergence term and the three directional derivatives produce
the real-time variation in the chosen slot of the test tensor. -/
theorem transpose_product (Δ : ℝ) (i : Fin n) (k : Fin 10) (f : Fin n → RealTest)
    (d : RealTest) (hd : ∀ x, d x = (Δ - 3) * Ward.weight k x * f i x -
      fderiv ℝ (f i) x (Ward.velocity k x)) (u : Test 2 n)
    (hu : ∀ x, u x = ∏ j, (f j (x j) : ℂ)) (V : Fin 3 → Test 2 n)
    (hv : ∀ a x, V a x = (Ward.velocity k (x i) a : ℂ) * u x) (x : Config 2 n) :
    (Δ : ℂ) * (Ward.weight k (x i) : ℂ) * u x - (∑ a, testDeriv i a (V a) x) =
      ∏ j, (Function.update f i d j (x j) : ℂ) := by
  have hprod : (∏ j, (Function.update f i d j (x j) : ℂ)) = spectators f x i * d (x i) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have hsum : ∑ a : Fin 3, Ward.velocity k (x i) a • (Pi.single a (1 : ℝ) : Point 2) =
      Ward.velocity k (x i) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hdiff := congrArg (fderiv ℝ (f i) (x i)) hsum
  simp only [map_sum, map_smul, smul_eq_mul] at hdiff
  rw [hprod, hd, ← hdiff]
  simp only [derivative_at hu i k V hv x, product_at hu x i, Fin.sum_univ_three]
  push_cast
  ring

#check @velocity_diagonal
#print axioms velocity_diagonal
#check @transpose_product
#print axioms transpose_product

end StressTensor.IsingIII.OPE.Buffered.Tube.Motion
end
