module

public import UniqueCFT.Lattice.Report.Null.Coefficient
public import UniqueCFT.Lattice.Report.Speed.Weight
public import Mathlib.Data.Nat.Factorial.Basic

/-! The exact resampling kernel with coefficients in an augmented
finite algebra. Factor out the ordinary real conditional probability.
Both the remaining exponential and its normalizer are finite sums
because the augmentation ideal is nilpotent. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Resampling

open QFTModel.Ising3D Radial
open scoped Classical TensorProduct

abbrev Word (Y : Type) (k : ℕ) := ↥(box k) → Y

variable {A Y : Type} [CommRing A] [Algebra ℝ A] [Fintype Y]
    (B : Base A) (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y)
    (k : ℕ) (x : Site → Y) (z : Word Y k)

/-- Scalar part of the radial coordinates. -/
def realPart : Space Y := coefficient B.residue.toLinearMap q

def p : ℝ := (finite w x (fun _ => a) (realPart B q)).mass z

def energy : A :=
  TensorProduct.rid ℝ A (((score w x z (fun _ => a)).toLinearMap.lTensor A) q)

def delta : A :=
  energy w a q k x z - algebraMap ℝ A (score w x z (fun _ => a) (realPart B q))

def exponential : A :=
  ∑ j ∈ Finset.range B.order,
    (j.factorial : ℝ)⁻¹ • (delta B w a q k x z)^j

def normalizer : A :=
  ∑ y : Word Y k, p B w a q k x y • exponential B w a q k x y

def reciprocal : A :=
  ∑ j ∈ Finset.range B.order, (1-normalizer B w a q k x)^j

def correction : A :=
  reciprocal B w a q k x * exponential B w a q k x z

def mass : A := p B w a q k x z • correction B w a q k x z

theorem p_pos : 0 < p B w a q k x z := Law.positive _ _

theorem p_total : ∑ z : Word Y k, p B w a q k x z = 1 :=
  (finite w x (fun _ : ↥(box k) => a) (realPart B q)).total

theorem energy_apply (l : A →ₗ[ℝ] ℝ) :
    l (energy w a q k x z) = score w x z (fun _ => a) (coefficient l q) := by
  induction q using TensorProduct.inductionOn with
  | tmul c u =>
    simp [energy,mul_comm]
  | add q r hq hr => simp only [energy,map_add] at hq hr ⊢; rw [hq,hr]

end UniqueCFT.Report.Null.Resampling
end
