module

public import UniqueCFT.Lattice.Report.Arc.Posterior
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-! Extract a genuine conditional probability before estimating
coefficients. This avoids an exponentially large cost for the
inverse probability of a whole box of reports. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Posterior

open QFTModel.Ising3D Null Radial
open scoped Classical TensorProduct

variable {A Y : Type} [CommRing A] [Algebra ℝ A] [Fintype Y] {n : ℕ}
    {B : Null.Base A} (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y)
    (T : Reading B n Y) (j : ℕ) (x e : Site → Y) (z : Resampling.Word Y (size n j))

def probability : ℝ :=
  B.residue (weight w a q T j x e z) / B.residue (partition w a q T j x e)

def adjusted (y : Response.Block.Table n Y) (b : Y) : A :=
  (B.residue (T.value y b))⁻¹ • T.value y b

def product : A := ∏ i ∈ box j, adjusted T (panel n j a z i) (x i)

def scaled : A := Resampling.correction B w a q (size n j) e z * product a T j x z

def average : A := ∑ t, probability w a q T j x e t • scaled w a q T j x e t

def scaleInverse : A :=
  ∑ d ∈ Finset.range B.order, (1 - average w a q T j x e)^d

theorem probability_pos : 0 < probability w a q T j x e z :=
  div_pos (weight_pos _ _ _ _ _ _ _ _) (partition_pos _ _ _ _ _ _ _)

theorem probability_total : ∑ t, probability w a q T j x e t = 1 := by
  simp only [probability,←Finset.sum_div,←map_sum]
  exact div_self (partition_pos w a q T j x e).ne'

theorem adjusted_one (y : Response.Block.Table n Y) (b : Y) :
    B.residue (adjusted T y b) = 1 := by
  rw [adjusted,map_smul,smul_eq_mul,inv_mul_cancel₀ (T.positive y b).ne']

theorem likelihood_scaled :
    B.residue (likelihood a T j x z) • product a T j x z = likelihood a T j x z := by
  rw [likelihood,map_prod,product,←Finset.prod_smul]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [adjusted,smul_smul,mul_inv_cancel₀ (T.positive _ _).ne',one_smul]

theorem weight_scaled :
    B.residue (weight w a q T j x e z) • scaled w a q T j x e z =
      weight w a q T j x e z := by
  rw [weight,map_mul,Resampling.residue_mass,scaled,mul_smul,
    ←mul_smul_comm,likelihood_scaled,←smul_mul_assoc]
  rfl

theorem average_eq : average w a q T j x e =
    (B.residue (partition w a q T j x e))⁻¹ • partition w a q T j x e := by
  rw [average,partition,Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [probability,div_eq_inv_mul,mul_smul,weight_scaled]
  rfl

theorem mass_scaled :
    mass w a q T j x e z =
      probability w a q T j x e z •
        (scaleInverse w a q T j x e * scaled w a q T j x e z) := by
  rw [probability,div_eq_inv_mul,mul_smul,←mul_smul_comm,weight_scaled,
    scaleInverse,average_eq,mass,normFactor,inverse,smul_mul_assoc]

end UniqueCFT.Report.Arc.Posterior
end
