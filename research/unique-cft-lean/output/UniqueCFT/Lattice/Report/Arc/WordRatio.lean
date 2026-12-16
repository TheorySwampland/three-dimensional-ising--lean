module

public import UniqueCFT.Lattice.Report.Arc.Cylinder
public import UniqueCFT.Lattice.Report.Arc.Erase

/-! Reweighting the report by a replacement word. The change depends
only on the fine panels whose letters have been replaced. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Posterior

open QFTModel.Ising3D Null Radial Instrument
open Null.Resampling (Word included)
open scoped Classical TensorProduct

variable {Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A]
    {B : Null.Base A} {n j m : ℕ} (T : Reading B n Y)

def odds (i : Site) (b c : Y) (y : Site → Y) :=
  T.value (observed i y) c * inverse B (T.value (observed i y) b)

def wordOdds (k : ℕ) (x : Site → Y) (v : Word Y k) (y : Site → Y) :=
  ∏ i ∈ box k, odds T i (x i) (overwrite (box k) x v i) y

theorem wordOdds_local (k : ℕ) (x : Site → Y) (v : Word Y k) (y z : Site → Y)
    (h : ∀ i ∈ box (size n k), y i = z i) :
    wordOdds T k x v y = wordOdds T k x v z := by
  refine Finset.prod_congr rfl fun i hi => ?_
  have he : observed (n := n) i y = observed i z :=
    funext fun d => h _ (cell_in (Formula.offset n i d).property hi)
  rw [odds,odds,he]

def ratio [FiniteDimensional ℝ A] (k : ℕ) (x : Site → Y) (v : Word Y k) : Local A Y :=
  cylinder (wordOdds_local T k x v)

theorem eval_ratio [FiniteDimensional ℝ A] (k : ℕ) (x : Site → Y) (v : Word Y k)
    (y : Site → Y) : eval y (ratio T k x v) = wordOdds T k x v y :=
  eval_cylinder _ y

theorem likelihood_replace (a : Y) (hm : m ≤ j)
    (x e : Site → Y) (v : Word Y m) (z : Word Y (size n j)) :
    likelihood a T j (overwrite (box m) x v) z =
      likelihood a T j x z * wordOdds T m x v (overwrite (box (size n j)) e z) := by
  let x' := overwrite (box m) x v
  have he : (∏ i ∈ box j \ box m, T.value (panel n j a z i) (x' i)) =
      ∏ i ∈ box j \ box m, T.value (panel n j a z i) (x i) :=
    Finset.prod_congr rfl fun _ hi => by simp [x',overwrite,(Finset.mem_sdiff.mp hi).2]
  change likelihood a T j x' z = _
  rw [likelihood,likelihood,←Finset.prod_sdiff (included hm),he,
    ←Finset.prod_sdiff (included hm) (f := fun i => T.value (panel n j a z i) (x i)),
    mul_assoc,wordOdds,←Finset.prod_mul_distrib]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun i hi => ?_)
  rw [odds,observed_eq a e z (included hm hi),mul_left_comm,
    mul_comm _ (inverse _ _),inverse_mul _ (T.positive _ _),mul_one]

variable (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y)

theorem weight_replace (hm : m ≤ j) (x e : Site → Y) (v : Word Y m)
    (z : Word Y (size n j)) :
    weight w a q T j (overwrite (box m) x v) e z =
      weight w a q T j x e z * wordOdds T m x v (overwrite (box (size n j)) e z) := by
  rw [weight,weight,likelihood_replace T a hm x e,mul_assoc]

theorem odds_expect (hm : m ≤ j) (x e : Site → Y) (v : Word Y m) :
    expect w a q T j x e (wordOdds T m x v) =
      normFactor w a q T j x e * partition w a q T j (overwrite (box m) x v) e := by
  rw [expect_eq,partition]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun z _ => (weight_replace T w a q hm x e v z).symm)

theorem reweight (hm : m ≤ j) (x e : Site → Y) (v : Word Y m) (f : (Site → Y) → A) :
    expect w a q T j x e (wordOdds T m x v) *
      expect w a q T j (overwrite (box m) x v) e f =
    expect w a q T j x e (fun y => f y * wordOdds T m x v y) := by
  rw [odds_expect T w a q hm,mul_assoc,partition_expect,expect_eq]
  refine congrArg (normFactor w a q T j x e * ·) (Finset.sum_congr rfl fun z _ => ?_)
  rw [weight_replace T w a q hm x e,mul_assoc,mul_comm (wordOdds _ _ _ _ _)]

end UniqueCFT.Report.Arc.Posterior
end
