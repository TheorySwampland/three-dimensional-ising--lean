module

public import UniqueCFT.Lattice.Report.Projection.Pull
public import UniqueCFT.Lattice.Report.Projection.Linear
import Mathlib.Tactic.Ring

/-! Spin reversal on the actual space of rooted perturbations.
Changing the root letter after reversal restores the original anchor.
The operation intertwines the translated insertion and fixes every
physical single-site specification. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Projection

open QFTModel.Ising3D Radial
open scoped Classical

namespace Recoding

variable {A : Type} (φ : A → A) (a : A)

def turn : Recoding A where
  act x := φ ∘ x
  localize _ _ _ h j hj := congrArg φ (h j hj)

def mark : Recoding A where
  act x := φ ∘ Function.update x 0 a
  localize := by
    intro n x y h j hj
    exact congrArg φ (by
      by_cases hj' : j = 0
      · subst j
        simp
      simp only [Function.update_of_ne hj',h j hj])

theorem update_turn (x : Site → A) :
    φ ∘ Function.update x 0 a = Function.update (φ ∘ x) 0 (φ a) := by
  funext j
  by_cases hj : j = 0
  · subst j
    simp
  simp only [Function.comp_apply,Function.update_of_ne hj]

end Recoding

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {s : ℕ}

set_option synthInstance.maxHeartbeats 100000 in
def reversal (P : Protocol ν p) (w : Weight) (a : P.menu.A) : Space P.menu.A →L[ℝ] Space P.menu.A :=
  (Recoding.turn P.menu.flip).pull w a - (Recoding.mark P.menu.flip a).pull w a

set_option synthInstance.maxHeartbeats 100000 in
def symmetry (P : Protocol ν p) (w : Weight) (a : P.menu.A) : Space P.menu.A →L[ℝ] Space P.menu.A :=
  (1/2 : ℝ) • (ContinuousLinearMap.id ℝ _ + reversal P w a)

theorem reversal_apply (w : Weight) (a : P.menu.A) (u : Space P.menu.A)
    (n : ℕ) (y : Table P.menu.A n) :
    reversal P w a u n y = w.value^n * layer a
      (fun x => read w (P.menu.flip ∘ x) u -
        read w (P.menu.flip ∘ Function.update x 0 a) u) n y := by
  change (Recoding.turn P.menu.flip).pull w a u n y -
    (Recoding.mark P.menu.flip a).pull w a u n y = _
  rw [Recoding.pull_apply,Recoding.pull_apply,← mul_sub]
  cases n with
  | zero => rfl
  | succ n =>
    apply congrArg (_ * ·)
    simp only [layer,Recoding.turn,Recoding.mark]
    ring

theorem reversal_q (W : Allowed P s) (a : P.menu.A) (x : Site → P.menu.A) :
    W.q a (P.menu.flip ∘ x) - W.q a (P.menu.flip ∘ Function.update x 0 a) = W.q a x := by
  rw [Allowed.q,Allowed.q,Allowed.q,Recoding.update_turn,W.conditional_update,
    Function.update_self,Function.comp_apply,Law.logRatio_sub,Law.logRatio_sub,Law.logRatio_sub,
    W.conditional_flip,W.conditional_flip]
  ring

theorem reversal_fixed (w : Weight) (a : P.menu.A) (W : Allowed P s) :
    reversal P w a (W.radial w a) = W.radial w a := by
  apply lp.ext
  funext n y
  rw [reversal_apply,Allowed.radial_apply]
  simp only [Allowed.read_radial,reversal_q]

theorem symmetry_fixed (w : Weight) (a : P.menu.A) (W : Allowed P s) :
    symmetry P w a (W.radial w a) = W.radial w a := by
  rw [symmetry,smul_apply,add_apply,ContinuousLinearMap.id_apply,reversal_fixed,← two_smul ℝ,
    smul_smul]
  norm_num

variable {A : Type} {r C : ℝ} {f : (Site → A) → ℝ}

theorem Decay.turn (hf : Decay r C f) (φ : A → A) :
    Decay r C (fun x => f (φ ∘ x)) :=
  ⟨hf.pos,hf.lt,hf.nonneg,fun _ => hf.bound _,fun n _ _ h =>
    hf.vary n _ _ (fun j hj => congrArg φ (h j hj))⟩

theorem Decay.total_turn (hf : Decay r C f) (φ : A → A) (a : A) (x : Site → A) :
    total a f (φ ∘ x) - total a f (φ ∘ Function.update x 0 a) =
    total a (fun y => f (φ ∘ y)) x := by
  rw [total,total,total,← (hf.change_summable _ _).tsum_sub (hf.change_summable _ _)]
  apply tsum_congr
  intro i
  have h : Function.update (φ ∘ Function.update x 0 a) 0 a = Function.update (φ ∘ x) 0 a := by
    rw [Recoding.update_turn,Function.update_idem]
  rw [change,change,h,sub_sub_sub_cancel_right]
  rfl

theorem reversal_bracket (P : Protocol ν p) (w : Weight) (a : P.menu.A) {r C : ℝ}
    (f : (Site → P.menu.A) → ℝ) (hf : Decay r C f) (hw : w.value^2*r < 1) :
    reversal P w a (bracket w a f) = bracket w a (fun x => f (P.menu.flip ∘ x)) := by
  apply lp.ext
  funext n y
  rw [reversal_apply,(hf.turn _).bracket_apply hw]
  have he (x : Site → P.menu.A) : read w x (bracket w a f) = total a f x :=
    hf.read_bracket hw a x
  simp only [he,hf.total_turn]

set_option synthInstance.maxHeartbeats 100000 in
theorem symmetry_bracket (P : Protocol ν p) (w : Weight) (a : P.menu.A) {r C : ℝ}
    (f : (Site → P.menu.A) → ℝ) (hf : Decay r C f) (hw : w.value^2*r < 1) :
    symmetry P w a (bracket w a f) =
      bracket w a (fun x => (f x + f (P.menu.flip ∘ x))/2) := by
  let g := fun x => f (P.menu.flip ∘ x)
  have hg : Decay r C g := hf.turn _
  have he : (fun x => (f x + f (P.menu.flip ∘ x))/2) = (1/2:ℝ) • (f+g) := by
    funext x
    rw [Pi.smul_apply,smul_eq_mul,Pi.add_apply,one_div,inv_mul_eq_div]
  rw [he,(hf.add hg).bracket_smul hw,hf.bracket_add hg hw,
    symmetry,smul_apply,add_apply,ContinuousLinearMap.id_apply,reversal_bracket P w a f hf hw]

end UniqueCFT.Report.Projection
end
