module

public import UniqueCFT.Lattice.Report.Arc.Separation.Pair
import Mathlib.Tactic.Ring

/-! Stability of arbitrary finite posterior averages under replacing
a localized input by a rapidly close one. In this file the radius of
the finite posterior need only have polynomial growth. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Separation

open QFTModel.Ising3D Null Radial Posterior
open scoped Classical TensorProduct

variable {ι : Type*} {s : Scale ι} {Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A]
    {B : Null.Base A} {n : ℕ}
    (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y) (T : Reading B n Y)
    {F G F' G' : ι → Local A Y} {j : ι → ℕ}

def observed (k : ℕ) (x e : Site → Y) : Local A Y →ₗ[A] A where
  toFun f := expect w a q T k x e (fun y => eval y f)
  map_add' f g := by simp only [map_add,expect_add]
  map_smul' c f := by simp only [map_smul,smul_eq_mul,expect_mul,RingHom.id_apply]

theorem observed_apply (k : ℕ) (x e : Site → Y) (f : Local A Y) :
    observed w a q T k x e f = expect w a q T k x e (fun y => eval y f) := rfl

theorem covariance_eq (k : ℕ) (x e : Site → Y) (f g : Local A Y) :
    connected w a q T k x e f g = observed w a q T k x e (prod A Y f g) -
      observed w a q T k x e f * observed w a q T k x e g := by
  simp only [connected,observed_apply,eval_prod]

theorem covariance_split (k : ℕ) (x e : Site → Y) (f g f' g' : Local A Y) :
    connected w a q T k x e f g = connected w a q T k x e f' g' +
      connected w a q T k x e (f-f') g + connected w a q T k x e f' (g-g') := by
  simp only [covariance_eq,map_sub,LinearMap.sub_apply]
  ring

variable [FiniteDimensional ℝ A]

theorem observed_bound (hj : Short s j) (x e : ι → Site → Y) (hF : s.Rows F) :
    s.Value (fun i => observed w a q T (j i) (x i) (e i) (F i)) :=
  average_curried (massGrowth w a q T) hj.succ x e (fun i y => eval y (F i))
    ((hF.pull Prod.fst).value Prod.snd)

theorem connected_left (hj : Short s j) (x e : ι → Site → Y)
    (hF : s.Rows F) (hG : s.coarse.Rows G) :
    s.Value (fun i => connected w a q T (j i) (x i) (e i) (F i) (G i)) := by
  simp only [covariance_eq]
  exact (observed_bound w a q T hj x e (hF.prod hG)).sub
    ((observed_bound w a q T hj x e hF).mul
      (observed_bound w a q T (s := s.coarse) hj x e hG))

theorem connected_right (hj : Short s j) (x e : ι → Site → Y)
    (hF : s.coarse.Rows F) (hG : s.Rows G) :
    s.Value (fun i => connected w a q T (j i) (x i) (e i) (F i) (G i)) := by
  simp only [covariance_eq]
  exact (observed_bound w a q T hj x e (hG.left hF)).sub
    ((observed_bound w a q T hj x e hG).left
      (observed_bound w a q T (s := s.coarse) hj x e hF))

theorem connected_of_trim (hj : Short s j) (x e : ι → Site → Y)
    (hf : s.Rows (fun i => F i - F' i)) (hg : s.Rows (fun i => G i - G' i))
    (hF : s.coarse.Rows F') (hG : s.coarse.Rows G)
    (h : s.Value (fun i => connected w a q T (j i) (x i) (e i) (F' i) (G' i))) :
    s.Value (fun i => connected w a q T (j i) (x i) (e i) (F i) (G i)) :=
  ((h.add (connected_left w a q T hj x e hf hG)).add
    (connected_right w a q T hj x e hF hg)).congr fun i =>
    (covariance_split w a q T _ _ _ (F i) (G i) (F' i) (G' i)).symm

theorem observed_reverse (k : ℕ) (x e : Site → Y) (f : Local A Y) :
    observed w a q T k x e f = discrepancy w a q T k x e f + eval x (reverse w a q T f) :=
  (sub_add_cancel _ _).symm

theorem bias (k : ℕ) (x e : Site → Y) (f g : Local A Y) :
    let R := reverse w a q T
    let D := discrepancy w a q T k x e
    connected w a q T k x e f g - eval x (limitPair R f g) =
      D (prod A Y f g) - D f * observed w a q T k x e g - eval x (R f) * D g := by
  dsimp only
  rw [covariance_eq,limitPair,map_sub,eval_prod,observed_reverse w a q T k x e f,
    observed_reverse w a q T k x e (prod A Y f g),observed_reverse w a q T k x e g]
  ring

variable {w a q T}

theorem approximate (h : Solved w a q T) (hj : Short s j) (x e : ι → Site → Y)
    {m : ι → ℕ} (hm : ∀ i, delay h * (m i+1) ≤ j i) (hs : near s j)
    (hf : ∀ i, ReadsBox (m i) (F i)) (hg : ∀ i, ReadsBox (m i) (G i))
    (hF : s.coarse.Rows F) (hG : s.coarse.Rows G) :
    s.Value (fun i => connected w a q T (j i) (x i) (e i) (F i) (G i) -
      eval (x i) (limitPair (reverse w a q T) (F i) (G i))) := by
  have h₁ := finite_error h hm hs x e (fun i => (hf i).prod (hg i)) (hF.prod hG)
  have h₂ := (finite_error h hm hs x e hf hF).mul
    (observed_bound w a q T (s := s.coarse) hj x e hG)
  have h₃ := (finite_error h hm hs x e hg hG).left ((hF.map h.continuous).value x)
  exact ((h₁.sub h₂).sub h₃).congr fun i => (bias w a q T _ _ _ (F i) (G i)).symm

end UniqueCFT.Report.Arc.Separation
end
