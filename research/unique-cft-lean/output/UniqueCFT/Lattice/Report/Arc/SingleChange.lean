module

public import UniqueCFT.Lattice.Report.Arc.WordLaw

/-! Elementary changes of one letter generate the ratios for
arbitrary words. Their products are taken inside the actual
posterior, not as products of independent averaged factors. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Posterior

open QFTModel.Ising3D Null Radial Instrument
open Null.Resampling (Word)
open scoped Classical TensorProduct

variable {Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A]
    {B : Null.Base A} {n : ℕ} (T : Reading B n Y)

theorem odds_reads (i : Site) (b c : Y) (y z : Site → Y)
    (h : ∀ j ∈ Seam.cell n i, y j = z j) : odds T i b c y = odds T i b c z := by
  have he : observed (n := n) i y = observed i z :=
    funext fun d => h _ (Formula.offset n i d).property
  rw [odds,odds,he]

variable [FiniteDimensional ℝ A]

def single (i : Site) (b c : Y) : Local A Y := cylinder (odds_reads T i b c)

theorem eval_single (i : Site) (b c : Y) (y : Site → Y) :
    eval y (single T i b c) = odds T i b c y := eval_cylinder _ y

theorem single_ratio (m : ℕ) (x : Site → Y) (z : Word Y m) (i : ↥(box m)) (c : Y) :
    ratio T m (overwrite (box m) x z) (Function.update z i c) =
      single T i.val (z i) c := by
  refine eval_ext fun y => ?_
  rw [eval_ratio,eval_single,wordOdds,Finset.prod_eq_single_of_mem i.val i.property]
  · rw [overwrite_val,overwrite_val,Function.update_self]
  intro j hj hn
  let d : ↥(box m) := ⟨j,hj⟩
  have he : d ≠ i := fun h => hn (congrArg Subtype.val h)
  change odds T d.val _ _ y = 1
  rw [overwrite_val _ _ d,overwrite_val _ _ d,Function.update_of_ne he,odds,mul_comm,
    inverse_mul _ (T.positive _ _)]

theorem ratio_chain (m : ℕ) (x : Site → Y) (v z : Word Y m) :
    prod A Y (ratio T m (overwrite (box m) x v) z) (ratio T m x v) = ratio T m x z := by
  refine eval_ext fun y => ?_
  rw [eval_prod,eval_ratio,eval_ratio,eval_ratio,wordOdds,wordOdds,wordOdds,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j hj => ?_
  let i : ↥(box m) := ⟨j,hj⟩
  rw [overwrite_val _ z i,overwrite_val _ z i,overwrite_val _ v i,odds,odds,odds]
  rw [mul_assoc,←mul_assoc (inverse _ _),inverse_mul _ (T.positive _ _),one_mul]

theorem ratio_self (m : ℕ) (x y : Site → Y) :
    eval y (ratio T m x ((box m).restrict x)) = 1 := by
  rw [eval_ratio,wordOdds]
  exact Finset.prod_eq_one fun i hi => by
    rw [overwrite_val _ _ ⟨i,hi⟩,odds]
    exact (mul_comm _ _).trans (inverse_mul B (T.positive _ _))

variable {T} {w : Weight} {a : Y} {q : A ⊗[ℝ] Space Y}

theorem Solved.single_change (h : Solved w a q T)
    (m : ℕ) (x : Site → Y) (z : Word Y m) (i : ↥(box m)) (c : Y) (f : Local A Y) :
    eval (overwrite (box m) x z) (reverse w a q T (single T i.val (z i) c)) *
      eval (overwrite (box m) x (Function.update z i c)) (reverse w a q T f) =
      eval (overwrite (box m) x z)
        (reverse w a q T (prod A Y f (single T i.val (z i) c))) := by
  have he : overwrite (box m) (overwrite (box m) x z) (Function.update z i c) =
      overwrite (box m) x (Function.update z i c) := by
    funext d
    by_cases hd : d ∈ box m <;> simp [overwrite,hd]
  simpa only [he,single_ratio] using h.word_change m (overwrite (box m) x z) (Function.update z i c) f

end UniqueCFT.Report.Arc.Posterior
end
