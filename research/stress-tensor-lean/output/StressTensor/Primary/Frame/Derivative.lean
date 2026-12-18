module

public import StressTensor.Primary.Frame.Rotation
public import StressTensor.Unitarity.Action
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Module

/-! A covector transported by a plane rotation has the opposite generator
to a slot of the radial stress. Their derivative terms cancel after summing
the shared index. -/

@[expose] public section
noncomputable section
namespace StressTensor.Primary.Frame

open Real Matrix QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.TwoPoint (transform_comp transform_cancel transform_id reflection_rotate)

variable {ν : CriticalState} {p : NormalizationTest} {m : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p m μ)
    {i j : Fin 3}

open StressTensor.Unitarity

theorem velocity (hij : i ≠ j) (u : Point 2) (k : Fin 3) (t : ℝ) :
    HasDerivAt (fun a => planeTurn i j a u k) (-2 * slot i j k (planeTurn i j t u)) t := by
  have hd : HasDerivAt (fun a : ℝ => 2*a) 2 t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul 2
  by_cases hki : k = i
  · subst k
    simp only [planeTurn_i hij,slot,ite_true,planeTurn_j hij]
    convert (hd.cos.mul_const (u i)).sub (hd.sin.mul_const (u j)) using 1
    ring
  by_cases hkj : k = j
  · subst k
    simp only [planeTurn_j hij,slot,ite_eq_right hki,ite_true,planeTurn_i hij]
    convert (hd.sin.mul_const (u i)).add (hd.cos.mul_const (u j)) using 1
    ring
  simpa only [planeTurn_other hki hkj,slot,ite_eq_right hki,ite_eq_right hkj,mul_zero]
    using hasDerivAt_const t (planeTurn i j t u k)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem slot_cancel (hij : i < j) (u : Point 2) (V G : Fin 3 → E) :
    (∑ k, (u k • ((-2:ℝ) • slot i j k V + G k) +
      (-2 * slot i j k u) • V k)) = ∑ k, u k • G k := by
  fin_cases i <;> fin_cases j <;> norm_num at hij
  all_goals simp [Fin.sum_univ_three, slot]; module

theorem sum_deriv (hij : i < j) (u : Point 2) (V : ℝ → Fin 3 → E)
    (G : Fin 3 → E) (t : ℝ)
    (hV : ∀ k, HasDerivAt (fun s => V s k) ((-2:ℝ) • slot i j k (V t) + G k) t) :
    HasDerivAt (fun s => ∑ k, planeTurn i j s u k • V s k)
      (∑ k, planeTurn i j t u k • G k) t := by
  rw [← slot_cancel hij (planeTurn i j t u) (V t) G]
  exact HasDerivAt.fun_sum fun k _ => (velocity hij.ne u k t).smul (hV k)

theorem double_sum_deriv (hij : i < j) (u v : Point 2)
    (V : ℝ → Fin 3 → Fin 3 → E) (t : ℝ)
    (hV : ∀ k l, HasDerivAt (fun s => V s k l)
      ((-2:ℝ) • (slot i j k (fun r => V t r l) + slot i j l (V t k))) t) :
    HasDerivAt (fun s => ∑ k, ∑ l, (planeTurn i j s u k * planeTurn i j s v l) • V s k l)
      0 t := by
  let W (s : ℝ) (k : Fin 3) := ∑ l, planeTurn i j s v l • V s k l
  have hW (k : Fin 3) :
      HasDerivAt (fun s => W s k) ((-2:ℝ) • slot i j k (W t) + (0:E)) t := by
    have h₁ := sum_deriv hij v (fun s => V s k)
      (fun l => (-2:ℝ) • slot i j k (fun r => V t r l)) t (fun l => by
        rw [← smul_add,add_comm]
        exact hV k l)
    have hs (c : ℝ) (x : E) : c • ((-2:ℝ) • x) = (-2:ℝ) • (c • x) :=
      smul_comm _ _ _
    simp only [hs,← Finset.smul_sum] at h₁
    have he : (∑ l, planeTurn i j t v l • slot i j k (fun r => V t r l)) = slot i j k (W t) := by
      unfold slot
      split
      · rfl
      split
      · simp [W]
      simp
    rw [he] at h₁
    rw [add_zero]
    exact h₁
  have h := sum_deriv hij u W (fun _ => 0) t hW
  simpa only [W, Finset.smul_sum, smul_zero, Finset.sum_const_zero, smul_smul] using h

end StressTensor.Primary.Frame
end
