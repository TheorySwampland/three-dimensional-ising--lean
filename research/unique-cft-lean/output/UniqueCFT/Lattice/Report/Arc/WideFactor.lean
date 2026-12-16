module

public import UniqueCFT.Lattice.Report.Arc.Wide
public import UniqueCFT.Lattice.Report.Arc.Bound.Factor
public import UniqueCFT.Lattice.Report.Arc.Bound.Scaled
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-! Extract the real probability on the actual trial volume. The
additional fine shell changes only the real prior and its correction.
The observation factors have exactly the same normalization as in
the aligned volume. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Wide

open QFTModel.Ising3D Null Radial Instrument Filter
open scoped Classical TensorProduct Topology

variable {Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A]
    {B : Null.Base A} {n : ℕ}
    (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y) (T : Reading B n Y)

open Posterior (adjusted adjusted_one)

variable (j : ℕ) (x e : Site → Y) (z : Resampling.Word Y (size n j))

def probability : ℝ :=
  B.residue (weight w a q T j x e z) / B.residue (partition w a q T j x e)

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

theorem weight_scaled : B.residue (weight w a q T j x e z) • scaled w a q T j x e z =
    weight w a q T j x e z := by
  have ht : B.residue (likelihood a T j x z) • product a T j x z = likelihood a T j x z := by
    rw [likelihood,map_prod,product,← Finset.prod_smul]
    exact Finset.prod_congr rfl fun i _ => by
      rw [adjusted,smul_smul,mul_inv_cancel₀ (T.positive _ _).ne',one_smul]
  rw [weight,map_mul,Resampling.residue_mass,scaled,mul_smul,←mul_smul_comm,ht,←smul_mul_assoc]
  rfl

theorem mass_scaled :
    mass w a q T j x e z = probability w a q T j x e z •
      (scaleInverse w a q T j x e * scaled w a q T j x e z) := by
  have ht : average w a q T j x e =
      (B.residue (partition w a q T j x e))⁻¹ • partition w a q T j x e := by
    rw [average,partition,Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [probability,div_eq_inv_mul,mul_smul,weight_scaled]
    rfl
  rw [probability,div_eq_inv_mul,mul_smul,←mul_smul_comm,weight_scaled,
    scaleInverse,ht,mass,normFactor,Posterior.inverse,smul_mul_assoc]

end UniqueCFT.Report.Arc.Wide
end

