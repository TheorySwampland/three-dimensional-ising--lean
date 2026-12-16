module

public import UniqueCFT.Lattice.Report.Null.Resampling.Relabel
public import UniqueCFT.Lattice.Report.Null.Resampling.Cross
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Linarith

/-! Equivariance of the full finite-ring resampling probabilities.
The unnormalized energy is allowed to change by an exterior-dependent
constant. It cancels by cross multiplication and normalization. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Relabel

open QFTModel.Ising3D Radial Instrument Resampling
open scoped Classical TensorProduct

variable {Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A]
    {r : Relabel Y} {w : Weight} {a : Y} {k : ℕ}
    {v : Space Y} {q : A ⊗[ℝ] Space Y}

theorem Symmetric.score_cross (h : r.Symmetric w v) (hv : Consistent w a v)
    (x : Site → Y) (z u : Word Y k) :
    score w (r.table x) (r.word k z) (fun _ => a) v + score w x u (fun _ => a) v =
    score w (r.table x) (r.word k u) (fun _ => a) v + score w x z (fun _ => a) v := by
  let H := fun t : Word Y k =>
    score w (r.table x) (r.word k t) (fun _ => a) v - score w x t (fun _ => a) v
  have ht (t : Word Y k) (d : ↥(box k)) (b : Y) : H (Function.update t d b) = H t := by
    have he := hv (r.table x) (r.word k t) (r.index k d) (r.letter b)
    rw [overwrite_table,word_apply,show (r.index k d).val = r.site d.val from rfl,
      h.evaluation,←hv x t d b] at he
    unfold H
    rw [word_update]
    linarith only [he]
  have hp (L : List ↥(box k)) (t : Word Y k) : H (Brook.walk z t L) = H t := by
    induction L generalizing t with
    | nil => rfl
    | cons d L ih => rw [Brook.walk,ih,ht]
  have hs := hp Finset.univ.toList u
  rw [show Brook.walk z u Finset.univ.toList = z by funext d; simp [Brook.walk_mem]] at hs
  unfold H at hs
  linarith only [hs]

theorem SymmetricRing.mass_eq (h : r.SymmetricRing w q) (hv : RegularEnergy w a q)
    (B : Base A) (x : Site → Y) (z : Word Y k) :
    mass B w a q k (r.table x) (r.word k z) = mass B w a q k x z := by
  have he (u : Word Y k) :
      mass B w a q k (r.table x) (r.word k z) * mass B w a q k x u =
      mass B w a q k (r.table x) (r.word k u) * mass B w a q k x z := by
    apply mass_cross_of_add B w a q
    let b := Module.Basis.ofVectorSpace ℝ A
    apply b.ext_elem
    intro i
    have hh := (h (b.coord i)).score_cross (hv _) x z u
    rw [←energy_apply,←energy_apply,←energy_apply,←energy_apply,←map_add,←map_add] at hh
    exact hh
  have hs := Finset.sum_congr (show (Finset.univ : Finset (Word Y k)) = Finset.univ from rfl)
    (fun u _ => he u)
  have ht := Equiv.sum_comp (r.word k) (mass B w a q k (r.table x))
  rw [←Finset.mul_sum,←Finset.sum_mul,mass_total,ht,mass_total,mul_one,one_mul] at hs
  exact hs

end UniqueCFT.Report.Null.Relabel
end
