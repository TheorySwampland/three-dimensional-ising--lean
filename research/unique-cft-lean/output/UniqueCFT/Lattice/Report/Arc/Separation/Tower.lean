module

public import UniqueCFT.Lattice.Report.Arc.Separation.Finite
public import UniqueCFT.Lattice.Report.Arc.ShiftTower
public import UniqueCFT.Lattice.Report.Arc.Exterior

/-! Decoupling a displaced inner reading from an arbitrary exterior
factor. The finite-volume error is itself a posterior average of
the discrepancy at the inner radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Separation

open QFTModel.Ising3D Null Radial Posterior
open Projection (shift)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Classical TensorProduct

variable {Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A] {B : Null.Base A}
    {n j k : ℕ} {w : Weight} {a : Y} {q : A ⊗[ℝ] Space Y} {T : Reading B n Y}

omit [Fintype Y] in
def Outside (u : Site) (k : ℕ) (g : A ⊗[ℝ] ↥(localized Y)) : Prop :=
  ∀ x y, (∀ i, i ∉ box k → x i = y i) → eval (shift (-u) x) g = eval (shift (-u) y) g

omit [Fintype Y] in
theorem unshift (u : Site) (v : Site → Y) : shift (-u) (shift u v) = v :=
  funext fun i => by simp only [shift,←add_assoc,add_neg_cancel,zero_add]

theorem tower (hc : Resampling.RegularEnergy w a q) (ho : Odd n)
    (u : Site) (hk : k + latticeRadius u ≤ j) (x e : Site → Y)
    (f g : A ⊗[ℝ] ↥(localized Y)) (hg : Outside (n • u) (size n k) g) :
    expect w a q T j x e (fun y => eval y (prod A Y (shiftA A Y (n • u) f) g)) =
      expect w a q T j x e (fun y => expect w a q T k (shift u x) (shift (n • u) y)
        (fun z => eval z f) * eval y g) := by
  let F := fun y => eval y f * eval (shift (-(n • u)) y) g
  have he := expect_shift w a q T hc ho u hk x e F
  have h₀ : (fun y => eval y (prod A Y (shiftA A Y (n • u) f) g)) =
      F ∘ shift (n • u) := by
    funext y
    simp only [F,Function.comp_apply,unshift,eval_prod,shiftA_eval]
  rw [h₀,he]
  apply congrArg (expect w a q T j x e)
  funext y
  have h₁ := expect_mul_outer w a q T (shift u x) (shift (n • u) y)
    (fun z => eval z f) (fun z => eval (shift (-(n • u)) z) g) hg
  rw [unshift] at h₁
  exact h₁

variable [FiniteDimensional ℝ A]

theorem tower_error (hc : Resampling.RegularEnergy w a q) (ho : Odd n)
    (u : Site) (hk : k + latticeRadius u ≤ j) (x e : Site → Y)
    (f g : A ⊗[ℝ] ↥(localized Y)) (hg : Outside (n • u) (size n k) g) :
    expect w a q T j x e (fun y =>
        discrepancy w a q T k (shift u x) (shift (n • u) y) f * eval y g) =
      expect w a q T j x e (fun y => eval y (prod A Y (shiftA A Y (n • u) f) g)) -
        eval (shift u x) (reverse w a q T f) * expect w a q T j x e (fun y => eval y g) := by
  rw [tower hc ho u hk x e f g hg,←expect_mul]
  simp only [discrepancy,sub_mul,expect,mul_sub,Finset.sum_sub_distrib]

def residual (R : Module.End A (A ⊗[ℝ] ↥(localized Y))) (n : ℕ) (u : Site)
    (f g : A ⊗[ℝ] ↥(localized Y)) :=
  R (prod A Y (shiftA A Y (n • u) f) g) - prod A Y (shiftA A Y u (R f)) (R g)

theorem residual_eval (hc : Resampling.RegularEnergy w a q) (ho : Odd n)
    (u : Site) (hk : k + latticeRadius u ≤ j) (x e : Site → Y)
    (f g : A ⊗[ℝ] ↥(localized Y)) (hg : Outside (n • u) (size n k) g) :
    eval x (residual (reverse w a q T) n u f g) =
      expect w a q T j x e (fun y =>
        discrepancy w a q T k (shift u x) (shift (n • u) y) f * eval y g) +
      eval (shift u x) (reverse w a q T f) * discrepancy w a q T j x e g -
      discrepancy w a q T j x e (prod A Y (shiftA A Y (n • u) f) g) := by
  rw [tower_error hc ho u hk x e f g hg,discrepancy,discrepancy,mul_sub,residual,map_sub,
    eval_prod,shiftA_eval]
  abel

end UniqueCFT.Report.Arc.Separation
end
