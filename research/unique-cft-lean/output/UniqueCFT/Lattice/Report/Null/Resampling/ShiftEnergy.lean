module

public import UniqueCFT.Lattice.Report.Null.Resampling.Displace
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Linarith

/-! One-site consistency identifies all displaced small-box
energy differences, by connecting any two words one letter at a
time. This works at every real coordinate of a finite-ring state. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Resampling

open QFTModel.Ising3D Radial Instrument
open Projection (shift)
open Allowed (evaluation)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius latticeRadius_eq_zero)
open scoped Classical TensorProduct

variable {A Y : Type} [CommRing A] [Algebra ℝ A] {k m : ℕ}

private theorem sub_swap {x y u v : ℝ} : x-y=u-v ↔ x-u=y-v := by
  constructor <;> intro hh <;> linarith

private theorem invariant_word {I : Type} [Fintype I] [DecidableEq I]
    (H : (I → Y) → ℝ) (h : ∀ v d c, H (Function.update v d c) = H v)
    (u v : I → Y) : H u = H v := by
  have ht (L : List I) (b : I → Y) : H (Brook.walk u b L) = H b := by
    induction L generalizing b with
    | nil => rfl
    | cons d L ih => rw [Brook.walk,ih,h]
  have he : Brook.walk u v Finset.univ.toList = u := funext fun d => by simp [Brook.walk_mem]
  exact (congrArg H he.symm).trans (ht _ _)

variable [Fintype Y] {w : Weight} {a : Y} {v : Space Y} {q : A ⊗[ℝ] Space Y}

theorem Consistent.shift_difference (hv : Consistent w a v) (i : Site)
    (hkm : latticeRadius i + k ≤ m) (x : Site → Y) (z : Word Y m) (u : Word Y k) :
    let y := shift i (overwrite (box m) x z)
    score w x (insertAt i z u) (fun _ => a) v - score w x z (fun _ => a) v =
      score w y u (fun _ => a) v - score w y (portion i hkm z) (fun _ => a) v := by
  intro y
  let H := fun b : Word Y k =>
    score w x (insertAt i z b) (fun _ => a) v - score w y b (fun _ => a) v
  have ht (b : Word Y k) (d : ↥(box k)) (c : Y) : H (Function.update b d c) = H b := by
    have hs (r : Y) :
        evaluation (place i hkm d).val (overwrite (box m) x (insertAt i z b)) r =
          evaluation d.val (overwrite (box k) y b) r := by
      unfold y
      rw [←shift_insert i hkm]
      simp only [evaluation,place,Projection.shift,add_left_comm]
    have he : insertAt i z b (place i hkm d) = b d :=
      congrFun (portion_insert i hkm z b) d
    unfold H
    rw [insert_update i hkm,sub_swap,hv x,hv y,he,hs,hs]
  have hh := invariant_word H ht u (portion i hkm z)
  unfold H at hh
  rw [insert_portion,sub_swap] at hh
  exact hh

theorem RegularEnergy.shift_difference (hq : RegularEnergy w a q) (i : Site)
    (hkm : latticeRadius i + k ≤ m) (x : Site → Y) (z : Word Y m) (u : Word Y k) :
    let y := shift i (overwrite (box m) x z)
    energy w a q m x (insertAt i z u) - energy w a q m x z =
      energy w a q k y u - energy w a q k y (portion i hkm z) := by
  intro y
  let b := Module.Basis.ofVectorSpace ℝ A
  apply b.ext_elem
  intro r
  have ht := (hq (b.coord r)).shift_difference i hkm x z u
  dsimp only at ht
  rw [←energy_apply,←energy_apply,←energy_apply,←energy_apply,←map_sub,←map_sub] at ht
  exact ht

theorem RegularEnergy.compatible (hq : RegularEnergy w a q) : Compatible w a q := by
  intro i j hij x z u
  have hj : latticeRadius 0 + i ≤ j := by rwa [latticeRadius_eq_zero.mpr rfl,zero_add]
  have he : insertAt 0 z u = renew z u := by funext d; simp [insertAt,renew]
  have hp : portion 0 hj z = part hij z := by funext d; simp [portion,part,place,embed]
  have hs (y : Site → Y) : shift 0 y = y := by funext d; simp [Projection.shift]
  simpa only [he,hp,hs] using hq.shift_difference 0 hj x z u

end UniqueCFT.Report.Null.Resampling
end
