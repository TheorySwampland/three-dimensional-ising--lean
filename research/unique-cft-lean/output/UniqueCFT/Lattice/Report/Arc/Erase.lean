module

public import UniqueCFT.Lattice.Report.Arc.Tower
public import UniqueCFT.Lattice.Report.Null.Resampling.Balance

/-! Sum over the hidden inner coarse word before conditioning.
Every inner panel contributes exactly one. Only the outer likelihood
is left in the unnormalized reverse reading. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Posterior

open QFTModel.Ising3D Null Radial Instrument
open Null.Resampling (Word included)
open scoped Classical TensorProduct

variable {Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A]
    {B : Null.Base A} {n m j : ℕ}
    (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y) (T : Reading B n Y)

def observed (k : Site) (y : Site → Y) : Response.Block.Table n Y :=
  fun i => y (Formula.offset n k i).val

def outer (j m : ℕ) (x y : Site → Y) : A :=
  ∏ k ∈ box j \ box m, T.value (observed (n := n) k y) (x k)

omit [Fintype Y] in
theorem observed_eq (e : Site → Y) (z : Word Y (size n j)) {k : Site} (hk : k ∈ box j) :
    observed (n := n) k (overwrite (box (size n j)) e z) = panel n j a z k := by
  funext i
  have h := cell_in (Formula.offset n k i).property hk
  rw [observed,panel,overwrite,dite_eq_left h,Update.fill,dite_eq_left h]

theorem outer_invariant (ho : Odd n) (j m : ℕ) (x y : Site → Y) (u : Word Y (n*m)) :
    outer T j m x (overwrite (box (n*m)) y u) = outer T j m x y := by
  refine Finset.prod_congr rfl fun k hk => congrArg (fun z => T.value z (x k))
    (funext fun i => ?_)
  have hh := cell_out ho (Formula.offset n k i).property (Finset.mem_sdiff.mp hk).2
  have hs : (Formula.offset n k i).val ∉ box (n*m) :=
    fun hi => hh (included (Nat.le_add_right _ _) hi)
  rw [observed,observed,overwrite,dite_eq_right hs]

theorem erase_likelihood (hm : m ≤ j) (x e : Site → Y) (z : Word Y (size n j)) :
    ∑ v : Word Y m, likelihood a T j (overwrite (box m) x v) z =
      outer T j m x (overwrite (box (size n j)) e z) := by
  let L := fun (k : ↥(box m)) (b : Y) => T.value (panel n j a z k.val) b
  have hL : ∑ v : Word Y m, ∏ k : ↥(box m), L k (v k) = 1 := by
    rw [←Fintype.prod_sum L]
    exact Finset.prod_eq_one fun k _ => T.total _
  have he (v : Word Y m) : likelihood a T j (overwrite (box m) x v) z =
      outer T j m x (overwrite (box (size n j)) e z) * ∏ k : ↥(box m), L k (v k) := by
    rw [likelihood,←Finset.prod_sdiff (included hm)]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun k hk => ?_) ?_
    · rw [observed_eq a e z (Finset.mem_sdiff.mp hk).1,overwrite,
        dite_eq_right (Finset.mem_sdiff.mp hk).2]
    rw [←Finset.prod_coe_sort (box m)]
    exact Finset.prod_congr rfl fun k _ => by rw [overwrite_val]
  simp_rw [he]
  rw [←Finset.mul_sum,hL,mul_one]

theorem partition_expect (j : ℕ) (x e : Site → Y) (f : (Site → Y) → A) :
    partition w a q T j x e * expect w a q T j x e f =
      ∑ z, weight w a q T j x e z * f (overwrite (box (size n j)) e z) := by
  rw [expect_eq,←mul_assoc,mul_comm _ (normFactor _ _ _ _ _ _ _),normFactor_mul,one_mul]

theorem erase_report (hm : m ≤ j) (x e : Site → Y) (f : (Site → Y) → A) :
    (∑ v : Word Y m, partition w a q T j (overwrite (box m) x v) e *
      expect w a q T j (overwrite (box m) x v) e f) =
      ∑ z, Resampling.mass B w a q (size n j) e z *
        (outer T j m x (overwrite (box (size n j)) e z) *
        f (overwrite (box (size n j)) e z)) := by
  simp only [partition_expect,weight]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [←Finset.sum_mul,←Finset.mul_sum,erase_likelihood a T hm x e,mul_assoc]

end UniqueCFT.Report.Arc.Posterior
end
