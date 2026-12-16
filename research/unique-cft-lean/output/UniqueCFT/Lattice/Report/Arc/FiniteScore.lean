module

public import UniqueCFT.Lattice.Report.Arc.Project
import Mathlib.Tactic.Ring

/-! A fine spin change contributes its resampling score. Every
observed coarse letter adds one logarithmic score. Terms constant
in the hidden word cancel after normalization. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Radial
open scoped TensorProduct Classical

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    {Y : Type} [Fintype Y] {n : ℕ} {b : Base A}

namespace Posterior

variable (c : Base B) (D : Differential A B) (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y)
    (T : Reading b n Y) (j : ℕ) (x e : Site → Y) (z : Resampling.Word Y (size n j))

def reportScore (i : Site) : B :=
  D.logScore c T (panel n j a z i) (x i)

def jointScore : B :=
  Resampling.energy w a (D.dot.rTensor _ q) (size n j) e z +
    ∑ i ∈ box j, reportScore c D a T j x z i

def scoreCenter (n : ℕ) (j : ℕ) (e : Site → Y) : B :=
  ∑ v, D.project (Resampling.mass b w a q (size n j) e v) *
    Resampling.energy w a (D.dot.rTensor _ q) (size n j) e v

theorem dot_likelihood :
    D.dot (likelihood a T j x z) = D.project (likelihood a T j x z) *
      ∑ i ∈ box j, reportScore c D a T j x z i :=
  D.dot_product _ (fun i => T.value (panel n j a z i) (x i)) _
    (fun _ => (D.logScore_weight c T _ _).symm)

theorem dot_weight :
    D.dot (weight w a q T j x e z) = D.project (weight w a q T j x e z) *
      (jointScore c D w a q T j x e z - scoreCenter (b := b) D w a q n j e) := by
  rw [weight,D.leibniz,D.dot_mass,dot_likelihood c D,map_mul]
  unfold jointScore scoreCenter
  ring

theorem dot_posterior :
    D.dot (mass w a q T j x e z) = D.project (mass w a q T j x e z) *
      (jointScore c D w a q T j x e z - ∑ v,
        D.project (mass w a q T j x e v) * jointScore c D w a q T j x e v) := by
  let V := jointScore c D w a q T j x e
  let A := scoreCenter (b := b) D w a q n j e
  let m := mass w a q T j x e
  have hm : ∑ v, D.project (m v) = 1 := by rw [←map_sum,mass_total,map_one]
  have ht : ∑ v, D.project (m v) * (V v-A) =
      (∑ v, D.project (m v) * V v) - A := by
    simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hm,one_mul]
  have hd : D.dot (m z) = D.project (m z) *
      ((V z-A) - ∑ v, D.project (m v) * (V v-A)) :=
    D.dot_normalized (w := weight w a q T j x e) (normFactor_mul w a q T j x e)
      (fun v => V v - A) (dot_weight c D w a q T j x e) z
  rw [ht,sub_sub_sub_cancel_right] at hd
  exact hd

end Posterior

end UniqueCFT.Report.Arc
end
