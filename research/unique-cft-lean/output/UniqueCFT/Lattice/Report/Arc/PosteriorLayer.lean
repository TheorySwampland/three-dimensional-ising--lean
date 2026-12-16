module

public import UniqueCFT.Lattice.Report.Arc.PosteriorRow
public import UniqueCFT.Lattice.Report.Arc.Tower
import Mathlib.Tactic.Ring

/-! Separate the scalar part of the posterior tower from its
nilpotent parts. Multiplication by each centered basis vector raises
the ideal power, so the corresponding outer coefficient is a
functional of one lower order. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Posterior

open QFTModel.Ising3D Null Radial Instrument Filter
open scoped Classical TensorProduct Topology

variable {Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A]
    {B : Null.Base A} {n : ℕ}
    (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y) (T : Reading B n Y)

def center (B : Null.Base A) (c : A) : A := c - B.residue c • (1 : A)

def lower (B : Null.Base A) (l : A →ₗ[ℝ] ℝ) (c : A) : A →ₗ[ℝ] ℝ :=
  l.comp (LinearMap.mulRight ℝ (center B c))

theorem center_nil (B : Null.Base A) (c : A) : center B c ∈ B.ideal := by
  change B.residue (center B c) = 0
  rw [center,map_sub,map_smul,map_one,smul_eq_mul,mul_one,sub_self]

theorem lower_order {d : ℕ} {l : A →ₗ[ℝ] ℝ} (hl : ∀ y ∈ B.ideal^(d+1), l y = 0)
    (c : A) : ∀ y ∈ B.ideal^d, lower B l c y = 0 := by
  intro y hy
  apply hl (y*center B c)
  rw [pow_succ]
  exact Ideal.mul_mem_mul hy (center_nil B c)

theorem product_identity {ι : Type} [Fintype ι] (B : Null.Base A)
    (b : Module.Basis ι ℝ A) (l : A →ₗ[ℝ] ℝ) (c y : A) :
    l (c*y) = l c * B.residue y + ∑ i, lower B l (b i) c * b.coord i y := by
  have hs : y = B.residue y • (1:A) + ∑ i, b.coord i y • center B (b i) := by
    have h₁ : ∑ i, b.coord i y • b i = y := b.sum_repr y
    have h₂ := congrArg B.residue h₁
    simp only [map_sum,map_smul,smul_eq_mul] at h₂
    simp only [center,smul_sub,Finset.sum_sub_distrib,h₁,smul_smul,← Finset.sum_smul,h₂]
    exact (add_sub_cancel _ _).symm
  have ht := congrArg (fun z => l (c*z)) hs
  simp only [mul_add,Finset.mul_sum,mul_smul_comm,mul_one,map_add,map_sum,map_smul,smul_eq_mul] at ht
  rw [ht, mul_comm (l c)]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

set_option maxHeartbeats 600000 in
theorem row_tower {ι : Type} [Fintype ι] (b : Module.Basis ι ℝ A)
    (hc : Resampling.Compatible w a q) (ho : Odd n) {k j : ℕ} (hk : k ≤ j)
    (l : A →ₗ[ℝ] ℝ) (x e : Site → Y) (f : (Site → Y) → ℝ) :
    row w a q T l j x e f =
      row w a q T l j x e (fun v => row w a q T B.residue.toLinearMap k x v f) +
        ∑ i, row w a q T (lower B l (b i)) j x e
          (fun v => row w a q T (b.coord i) k x v f) := by
  rw [row_expect,expect_tower w a q T hc ho hk]
  conv_lhs =>
    rw [expect,map_sum]
    arg 2
    ext z
    rw [product_identity B b]
  rw [Finset.sum_add_distrib,Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun z i => lower B l (b i) (mass w a q T j x e z) *
      b.coord i (expect w a q T k x (overwrite (box (size n j)) e z)
        (fun y => algebraMap ℝ A (f y))))]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [row_apply]
    exact Finset.sum_congr rfl fun z _ => by rw [row_expect]; rfl
  apply Finset.sum_congr rfl
  intro i _
  rw [row_apply]
  exact Finset.sum_congr rfl fun z _ => by rw [row_expect]

end UniqueCFT.Report.Arc.Posterior
end

