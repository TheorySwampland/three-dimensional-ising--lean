module

public import UniqueCFT.Lattice.Report.Arc.PosteriorRow

/-! The actual trial uses a larger fine box than the union of
observed blocks. Its outer shell is summed with the hidden letters.
The normalized expectation is taken over this entire box. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Wide

open QFTModel.Ising3D Null Radial Instrument
open scoped Classical TensorProduct

variable {A : Type} [CommRing A] [Algebra ℝ A] {B : Null.Base A} {n : ℕ}
variable {Y : Type} [Fintype Y] (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y)
    (T : Reading B n Y) (j : ℕ) (x e : Site → Y) (z : Resampling.Word Y (n*(j+2)))

abbrev size (n j : ℕ) := n*(j+2)

def panel (n j : ℕ) (a : Y) (z : Resampling.Word Y (size n j)) (k : Site) :
    Response.Block.Table n Y :=
  fun i => Update.fill (box (size n j)) a z (Formula.offset n k i).val

def likelihood : A := ∏ k ∈ box j, T.value (panel n j a z k) (x k)

def weight : A :=
  Resampling.mass B w a q (size n j) e z * likelihood a T j x z

def partition : A := ∑ v, weight w a q T j x e v

def normFactor : A := Posterior.inverse B (partition w a q T j x e)

def mass : A := normFactor w a q T j x e * weight w a q T j x e z

def expect (f : (Site → Y) → A) :=
  ∑ v, mass w a q T j x e v * f (Instrument.overwrite (box (size n j)) e v)

theorem weight_pos : 0 < B.residue (weight w a q T j x e z) := by
  rw [weight,likelihood,map_mul,map_prod,Resampling.residue_mass]
  exact mul_pos (Resampling.p_pos _ _ _ _ _ _ _) (Finset.prod_pos fun _ _ => T.positive _ _)

theorem partition_pos : 0 < B.residue (partition w a q T j x e) := by
  rw [partition,map_sum]
  exact Finset.sum_pos (fun _ _ => weight_pos _ _ _ _ _ _ _ _) ⟨fun _ => a,Finset.mem_univ _⟩

theorem normFactor_mul : normFactor w a q T j x e * partition w a q T j x e = 1 :=
  Posterior.inverse_mul B (partition_pos w a q T j x e)

theorem mass_total : ∑ v, mass w a q T j x e v = 1 := by
  simp only [mass,← Finset.mul_sum]
  exact normFactor_mul w a q T j x e

theorem expect_eq (f : (Site → Y) → A) :
    expect w a q T j x e f = normFactor w a q T j x e *
      ∑ v, weight w a q T j x e v * f (Instrument.overwrite (box (size n j)) e v) := by
  simp only [expect,mass,Finset.mul_sum,mul_assoc]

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

end UniqueCFT.Report.Arc.Wide
end
