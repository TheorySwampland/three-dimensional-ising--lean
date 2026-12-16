module

public import UniqueCFT.Lattice.Report.Speed.Expansion
public import UniqueCFT.Lattice.Report.Radial.Map
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith

/-! A finite trial is a genuine vector in the radial Banach space.
Its layers vanish outside the box of coarse letters. The finite sum
of table embeddings therefore gives an analytic map at every point
of the ambient space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.Step

open QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)
open scoped Classical ENNReal

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} (D : Step P n w a)
    {x y : Site → P.menu.A} {k l : ℕ}

theorem logPartition_congr (h : ∀ i ∈ box k, x i = y i) :
    D.logPartition k x = D.logPartition k y := by
  funext u
  rw [logPartition,logPartition]
  refine congrArg Real.log (congrArg Speed.partition (funext fun z => ?_))
  rw [logWeight,logWeight]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i hi => by rw [h i hi])

theorem trial_congr (h : ∀ i ∈ box k, x i = y i) : D.trial k x = D.trial k y := by
  have hc : ∀ i ∈ box k, Function.update x 0 a i = Function.update y 0 a i := by
    intro i hi
    by_cases he : i = 0
    · simp [he]
    simp only [Function.update_of_ne he,h i hi]
  funext u
  rw [trial,trial,Function.update_eq_self,Function.update_eq_self,
    D.logPartition_congr h,D.logPartition_congr hc]

theorem trial_cut (h : k ≤ l) (x : Site → P.menu.A) :
    D.trial k (cut a l x) = D.trial k x := by
  apply D.trial_congr
  intro i hi
  exact cut_eq a x (mem_around.mpr (by
    rw [sub_zero]
    exact (mem_box_iff_latticeRadius_le.mp hi).trans h))

def scalarLayer (j k : ℕ) (y : Table P.menu.A k) (u : Space P.menu.A) :=
  w.value^k * layer a (fun x => D.trial (8*j) x u) k y

theorem scalarLayer_zero {j : ℕ} (h : 8*j < k) (y : Table P.menu.A k) :
    D.scalarLayer j k y = 0 := by
  cases k with
  | zero => omega
  | succ k =>
    funext u
    rw [scalarLayer,layer,D.trial_cut (Nat.le_of_lt_succ h),sub_self,mul_zero]
    rfl

theorem scalarLayer_analytic (j k : ℕ) (y : Table P.menu.A k) (u : Space P.menu.A) :
    AnalyticAt ℝ (D.scalarLayer j k y) u := by
  cases k with
  | zero => exact analyticAt_const.mul (D.trial_analytic _ _ _)
  | succ k =>
    exact analyticAt_const.mul ((D.trial_analytic _ _ _).sub (D.trial_analytic _ _ _))

def vectorTrial (j : ℕ) (u : Space P.menu.A) : Space P.menu.A :=
  ∑ k ∈ Finset.range (8*j+1),
    lp.singleContinuousLinearMap ℝ (fun i => Table P.menu.A i → ℝ) ∞ k
      (fun y => D.scalarLayer j k y u)

theorem vectorTrial_apply (j : ℕ) (u : Space P.menu.A) (k : ℕ) (y : Table P.menu.A k) :
    D.vectorTrial j u k y = D.scalarLayer j k y u := by
  rw [vectorTrial,lp.coeFn_sum,Finset.sum_apply]
  simp only [lp.singleContinuousLinearMap_apply]
  rw [Finset.sum_eq_single k]
  · rw [lp.single_apply_self]
  · intro i _ hi
    exact lp.single_apply_ne _ _ _ (Ne.symm hi)
  · intro hk
    have h : 8*j < k := by rw [Finset.mem_range] at hk; omega
    rw [lp.single_apply_self]
    funext z
    rw [D.scalarLayer_zero h]
    rfl

theorem vectorTrial_analytic (j : ℕ) (u : Space P.menu.A) :
    AnalyticAt ℝ (D.vectorTrial j) u := by
  apply Finset.analyticAt_fun_sum
  intro k _
  apply (ContinuousLinearMap.analyticAt _ _).fun_comp
  exact AnalyticAt.pi (fun y => D.scalarLayer_analytic j k y u)

theorem vectorTrial_continuous (j : ℕ) : Continuous (D.vectorTrial j) :=
  continuous_iff_continuousAt.mpr fun u => (D.vectorTrial_analytic j u).continuousAt

def vectorDerivative (j : ℕ) := fderiv ℝ (D.vectorTrial j)

theorem vectorDerivative_continuous (j : ℕ) : Continuous (D.vectorDerivative j) :=
  continuous_iff_continuousAt.mpr fun u => (D.vectorTrial_analytic j u).fderiv.continuousAt

end UniqueCFT.Report.Radial.Step
end
