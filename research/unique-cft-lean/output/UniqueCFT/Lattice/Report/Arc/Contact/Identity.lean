module

public import UniqueCFT.Lattice.Report.Arc.ResamplingSum
public import UniqueCFT.Lattice.Report.Arc.Far.Replace
import Mathlib.Tactic.Abel

/-! The exact derivative of finite-box resampling as a coefficientwise
sum of conditional covariances. A cutoff error and the conditional
product are kept together as a single summable row. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Contact

open QFTModel.Ising3D Null Radial Resampling
open Instrument (overwrite)
open scoped TensorProduct Classical

variable {A B Y : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]

def pair (P : Module.End B (Local B Y)) (J V : Local B Y) :=
  P (prod B Y J V) - prod B Y (P J) (P V)

def correction (P : Module.End B (Local B Y)) (J V : Local B Y) (χ : Site →₀ ℝ) (i : Site) :=
  (1-χ i) • pair P J (shiftA B Y i V) -
    χ i • prod B Y (P J) (P (shiftA B Y i V))

theorem correction_eq (P : Module.End B (Local B Y)) (J V : Local B Y)
    (χ : Site →₀ ℝ) (i : Site) :
    correction P J V χ i = pair P J (shiftA B Y i V) - χ i • P (prod B Y J (shiftA B Y i V)) := by
  simp only [correction,pair,sub_smul,one_smul,smul_sub]
  abel

variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] [Fintype Y]
    (b : Null.Base A) (c : Null.Base B) (D : Differential A B) (w : Weight) (a : Y)
    (q : A ⊗[ℝ] Space Y) (k : ℕ) (J : Local A Y)

theorem projection :
    D.project.toLinearMap.rTensor _ (project b w a q k J) =
      project c w a (D.project.toLinearMap.rTensor _ q) k (D.project.toLinearMap.rTensor _ J) := by
  apply eval_ext
  intro x
  simp only [Differential.eval_tensor,project_apply,AlgHom.toLinearMap_apply,map_sum,map_mul,
    mass_project b c D.project]

theorem differential (x : Site → Y) :
    let P := project c w a (D.project.toLinearMap.rTensor _ q) k
    let J₀ := D.project.toLinearMap.rTensor _ J
    eval x (D.dot.rTensor _ (project b w a q k J) - P (D.dot.rTensor _ J)) =
      covariance (mass c w a (D.project.toLinearMap.rTensor _ q) k x)
        (fun v => eval (overwrite (box k) x v) J₀)
        (energy w a (D.dot.rTensor _ q) k x) := by
  have he := D.dot_covariance (mass b w a q k x)
    (fun v => eval (overwrite (box k) x v) J) (energy w a (D.dot.rTensor _ q) k x)
    (fun v => Differential.dot_mass b w a q k x v D)
  simp only [mass_project b c D.project] at he
  simp only [map_sub,Differential.eval_tensor,project_apply,AlgHom.toLinearMap_apply]
  exact he

theorem pair_sum {V : Local B Y} (hV : Ratio w a V (D.dot.rTensor _ q))
    (l : B →ₗ[ℝ] ℝ) (x : Site → Y) :
    let P := project c w a (D.project.toLinearMap.rTensor _ q) k
    let J₀ := D.project.toLinearMap.rTensor _ J
    HasSum (fun i => l (eval x (pair P J₀ (shiftA B Y i V))))
      (l (eval x (D.dot.rTensor _ (project b w a q k J) - P (D.dot.rTensor _ J)))) := by
  intro P J₀
  let u := D.project.toLinearMap.rTensor _ q
  let f := fun v => eval (overwrite (box k) x v) J₀
  let F := fun i v => eval (overwrite (box k) x v) (shiftA B Y i V)
  let C := fun i => eval (overwrite (box k) x (fun _ => a)) (shiftA B Y i V)
  let H := covariance (mass c w a u k x) f
  have ht := covariance_sum (mass c w a u k x) f l (g := fun i v => F i v - C i)
    (G := energy w a (D.dot.rTensor _ q) k x) (hV.energy_sum k x)
  rw [differential b c D w a q k J x]
  refine ht.congr_fun fun i => ?_
  have hc : H (fun _ => C i) = 0 := covariance_const (mass_total c w a u k x) _ _
  have he : H (F i) = eval x (pair P J₀ (shiftA B Y i V)) := by
    simp only [H,covariance_apply,F,f,pair,P,u,map_sub,eval_prod,project_apply]
  exact congrArg l ((map_sub H (F i) (fun _ => C i)).trans
    ((congrArg (_ - ·) hc).trans ((sub_zero _).trans he))).symm

theorem correction_sum {V : Local B Y} (hV : Ratio w a V (D.dot.rTensor _ q))
    (χ : Site →₀ ℝ) (l : B →ₗ[ℝ] ℝ) (x : Site → Y) :
    let P := project c w a (D.project.toLinearMap.rTensor _ q) k
    let J₀ := D.project.toLinearMap.rTensor _ J
    HasSum (fun i => l (eval x (correction P J₀ V χ i)))
      (l (eval x (D.dot.rTensor _ (project b w a q k J) -
        P (D.dot.rTensor _ J + prod B Y J₀ (insertions V χ))))) := by
  intro P J₀
  let T := fun i => P (prod B Y J₀ (shiftA B Y i V))
  have hc : HasSum (fun i => l (eval x (χ i • T i)))
      (l (eval x (P (prod B Y J₀ (insertions V χ))))) := by
    rw [prod_insertions,weigh_linear]
    simp only [weigh,map_sum]
    exact hasSum_sum_of_ne_finset_zero fun i hi => by
      rw [Finsupp.notMem_support_iff.mp hi,zero_smul,map_zero,map_zero]
  simp only [correction_eq,map_add,sub_add_eq_sub_sub,map_sub]
  have hs := (pair_sum b c D w a q k J hV l x).sub hc
  simpa only [T,P,J₀,map_sub] using hs

end UniqueCFT.Report.Arc.Contact
end
