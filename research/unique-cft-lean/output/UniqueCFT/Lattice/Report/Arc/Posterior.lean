module

public import UniqueCFT.Lattice.Report.Null.Resampling.Normalize
public import UniqueCFT.Lattice.Report.Speed.Trial
import Mathlib.Algebra.Ring.GeomSum

/-! Conditioning on a finite block report over a local real algebra.
For odd block size the fine radius is chosen so the fine region is
exactly the union of the observed blocks. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Radial
open scoped Classical TensorProduct

variable {A : Type} [CommRing A] [Algebra ℝ A]

structure Reading (B : Null.Base A) (n : ℕ) (Y : Type) [Fintype Y] where
  value : Response.Block.Table n Y → Y → A
  positive : ∀ z b, 0 < B.residue (value z b)
  total : ∀ z, ∑ b, value z b = 1

variable {B : Null.Base A} {n : ℕ} {ν : CriticalState} {p : NormalizationTest}
    {P : Protocol ν p} {w : Weight} {a : P.menu.A}

def Reading.Matches (T : Reading B n P.menu.A) (D : Step P n w a)
    (q : A ⊗[ℝ] Space P.menu.A) : Prop :=
  ∀ z b, B.residue (T.value z b) =
    (D.rule.block n (D.gain (Resampling.realPart B q)) P.menu.mark z).mass b

namespace Posterior

variable {Y : Type} [Fintype Y] (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y)
    (T : Reading B n Y) (j : ℕ) (x e : Site → Y) (z : Resampling.Word Y (n*j+n/2))

abbrev size (n j : ℕ) := n*j+n/2

def panel (n j : ℕ) (a : Y) (z : Resampling.Word Y (size n j)) (k : Site) :
    Response.Block.Table n Y :=
  fun i => Update.fill (box (size n j)) a z (Formula.offset n k i).val

def likelihood : A := ∏ k ∈ box j, T.value (panel n j a z k) (x k)

def weight : A :=
  Resampling.mass B w a q (size n j) e z * likelihood a T j x z

def partition : A := ∑ v, weight w a q T j x e v

def inverse (B : Null.Base A) (y : A) :=
  (B.residue y)⁻¹ • ∑ k ∈ Finset.range B.order, (1 - (B.residue y)⁻¹ • y)^k

def normFactor : A := inverse B (partition w a q T j x e)

def mass : A := normFactor w a q T j x e * weight w a q T j x e z

def expect (f : (Site → Y) → A) :=
  ∑ v, mass w a q T j x e v * f (Instrument.overwrite (box (size n j)) e v)

theorem weight_pos : 0 < B.residue (weight w a q T j x e z) := by
  rw [weight,likelihood,map_mul,map_prod,Resampling.residue_mass]
  exact mul_pos (Resampling.p_pos _ _ _ _ _ _ _) (Finset.prod_pos fun _ _ => T.positive _ _)

theorem partition_pos : 0 < B.residue (partition w a q T j x e) := by
  rw [partition,map_sum]
  exact Finset.sum_pos (fun _ _ => weight_pos _ _ _ _ _ _ _ _) ⟨fun _ => a,Finset.mem_univ _⟩

theorem inverse_mul (B : Null.Base A) {y : A} (hy : 0 < B.residue y) : inverse B y * y = 1 := by
  have hz : B.residue (1-(B.residue y)⁻¹ • y) = 0 := by
    rw [map_sub,map_one,map_smul,smul_eq_mul,inv_mul_cancel₀ hy.ne',sub_self]
  have hh := geom_sum_mul_neg (1-(B.residue y)⁻¹ • y) B.order
  rw [sub_sub_cancel,Resampling.zero_power B hz,sub_zero] at hh
  rwa [inverse,smul_mul_assoc,← mul_smul_comm]

theorem normFactor_mul : normFactor w a q T j x e * partition w a q T j x e = 1 :=
  inverse_mul B (partition_pos w a q T j x e)

theorem mass_total : ∑ v, mass w a q T j x e v = 1 := by
  simp only [mass,← Finset.mul_sum]
  exact normFactor_mul w a q T j x e

theorem expect_eq (f : (Site → Y) → A) :
    expect w a q T j x e f = normFactor w a q T j x e *
      ∑ v, weight w a q T j x e v * f (Instrument.overwrite (box (size n j)) e v) := by
  simp only [expect,mass,Finset.mul_sum,mul_assoc]

end Posterior
end UniqueCFT.Report.Arc
end
