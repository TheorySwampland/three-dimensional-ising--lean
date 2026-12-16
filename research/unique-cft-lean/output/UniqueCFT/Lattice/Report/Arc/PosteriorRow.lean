module

public import UniqueCFT.Lattice.Report.Arc.Posterior
public import UniqueCFT.Lattice.Report.Arc.Row
public import UniqueCFT.Lattice.Report.Null.Evaluation

/-! Every real coordinate of the finite posterior is an exactly
linear functional of the observable. Finite changes of the coarse
table outside its reported box have no effect. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Posterior

open QFTModel.Ising3D Null Radial Instrument Filter
open scoped Classical TensorProduct Topology

variable {Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A]
    {B : Null.Base A} {n : ℕ}
    (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y) (T : Reading B n Y)

def row (l : A →ₗ[ℝ] ℝ) : Row Y := fun j x e =>
  ∑ z, l (mass w a q T j x e z) • (LinearMap.proj (overwrite (box (size n j)) e z) :
    ((Site → Y) → ℝ) →ₗ[ℝ] ℝ)

theorem row_apply (l : A →ₗ[ℝ] ℝ) (j : ℕ) (x e : Site → Y) (f : (Site → Y) → ℝ) :
    row w a q T l j x e f =
      ∑ z, l (mass w a q T j x e z) * f (overwrite (box (size n j)) e z) := by
  simp only [row,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul]

theorem row_expect (l : A →ₗ[ℝ] ℝ) (j : ℕ) (x e : Site → Y) (f : (Site → Y) → ℝ) :
    row w a q T l j x e f = l (expect w a q T j x e (fun y => algebraMap ℝ A (f y))) := by
  rw [row_apply,expect,map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one,map_smul,smul_eq_mul,mul_comm]

theorem row_const (l : A →ₗ[ℝ] ℝ) (j : ℕ) (x e : Site → Y) (c : ℝ) :
    row w a q T l j x e (fun _ => c) = l 1 * c := by
  rw [row_apply,← Finset.sum_mul,← map_sum,mass_total]

theorem row_local (l : A →ₗ[ℝ] ℝ) (j : ℕ) (e : Site → Y) (f : (Site → Y) → ℝ) :
    Reads (box j) (fun x => row w a q T l j x e f) := by
  intro x y he
  have hu (z) : likelihood a T j x z = likelihood a T j y z :=
    Finset.prod_congr rfl fun i hi => congrArg (T.value _) (he i hi)
  simp only [row_apply,mass,normFactor,partition,weight,hu]

theorem expect_add (j : ℕ) (x e : Site → Y) (f g : (Site → Y) → A) :
    expect w a q T j x e (fun y => f y + g y) =
      expect w a q T j x e f + expect w a q T j x e g := by
  simp only [expect,mul_add,Finset.sum_add_distrib]

theorem expect_mul (j : ℕ) (x e : Site → Y) (c : A) (f : (Site → Y) → A) :
    expect w a q T j x e (fun y => c * f y) = c * expect w a q T j x e f := by
  simp only [expect,Finset.mul_sum,mul_left_comm c]

def Solved : Prop :=
  ∃ M : ℕ, 0 < M ∧ ∀ l : A →ₗ[ℝ] ℝ, ∃ G, Limit M (row w a q T l) G

end UniqueCFT.Report.Arc.Posterior
end

