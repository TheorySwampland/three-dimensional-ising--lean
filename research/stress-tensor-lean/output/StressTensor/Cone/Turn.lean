module

public import StressTensor.Cone.Test
import StressTensor.Mirror.Reflection
import UniqueCFT.Lattice.Report.Spatial.CubeAxes
import Mathlib.Tactic.FinCases

/-! The two remaining spatial symmetries preserve the open chamber.
The exchange swaps the two one-mirror channels and leaves the signed
double-mirror channel fixed. -/

@[expose] public section
noncomputable section
namespace StressTensor.Cone

open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Coupling UniqueCFT.Radial StressTensor.Separation

/-- Point and color action preserving the chamber. -/
inductive Turn : Point 2 → Equiv.Perm (Fin 4) → Prop
  | third : Turn (axis 2) 1
  | swap : Turn (axis 1 - axis 0) (Equiv.swap 1 2)

theorem exchange_motion (x : Point 2) (i : Fin 3) :
    (mirror (axis 1 - axis 0)).motion x i = x (Equiv.swap 0 1 i) := by
  rw [← Mirror.implements_swap (i := 0) (j := 1) (by decide) x,
    UniqueCFT.Report.Spatial.Cube.exchange_act]

variable {v : Point 2} {e : Equiv.Perm (Fin 4)} {f : RealTest}

theorem Turn.chamber (h : Turn v e) {x : Point 2} (hx : Chamber x) :
    Chamber ((mirror v).motion x) := by
  cases h with
  | third =>
    simpa only [Chamber,mirror_axis,show (0:Fin 3) ≠ 2 by decide,show (1:Fin 3) ≠ 2 by decide,
      ite_false] using hx
  | swap =>
    simp only [Chamber,exchange_motion,Equiv.swap_apply_left,Equiv.swap_apply_right]
    exact ⟨hx.2,hx.1⟩

theorem Turn.probe (h : Turn v e) (hf : Probe f) : Probe ((mirror v).pull f) := by
  refine ⟨(mirror v).pull_compact hf.compact,fun x => ?_,fun x hx => ?_⟩
  · rw [Rigid.pull_apply]
    exact hf.nonneg _
  rw [show ⇑((mirror v).pull f) = ⇑f ∘ ⇑(mirror v).motion from
    funext ((mirror v).pull_apply f),tsupport_comp_eq_preimage] at hx
  simpa only [mirror_twice] using h.chamber (hf.chamber _ hx)

theorem Turn.act (h : Turn v e) (g : Fin 4) (x : Point 2) :
    (mirror v).motion (Separation.act g x) = Separation.act (e g) ((mirror v).motion x) := by
  funext i
  cases h with
  | third =>
    fin_cases i <;> norm_num [Separation.act,mirror_axis]
  | swap =>
    fin_cases g <;> fin_cases i <;> norm_num [Separation.act,exchange_motion,Equiv.swap_apply_def]

theorem Turn.twice (h : Turn v e) (g : Fin 4) : e (e g) = g := by
  cases h with
  | third => rfl
  | swap => exact Equiv.swap_apply_self _ _ _

theorem Turn.op (h : Turn v e) (g d : Fin 4) : e (Separation.op g d) = Separation.op (e g) (e d) := by
  cases h with
  | third => rfl
  | swap =>
    revert g d
    decide

theorem Turn.weight (h : Turn v e) (c g : Fin 4) : Cone.weight (e c) (e g) = Cone.weight c g := by
  cases h with
  | third => rfl
  | swap =>
    fin_cases c <;> fin_cases g <;> norm_num [Cone.weight,Equiv.swap_apply_def]

theorem Turn.test (h : Turn v e) (c : Fin 4) (f : RealTest) :
    Cone.test (e c) ((mirror v).pull f) = (mirror v).pull (Cone.test c f) := by
  ext x
  rw [test_apply,Rigid.pull_apply,test_apply,← Equiv.sum_comp e]
  exact Finset.sum_congr rfl fun g _ => by rw [h.weight,Rigid.pull_apply,h.act,h.twice]

theorem Turn.word (h : Turn v e) {n : ℕ} (c : Fin n → Fin 4) (f : Fin n → RealTest)
    (ω : TemperedField) :
    Cone.word (e ∘ c) (fun i => (mirror v).pull (f i)) ω =
      Cone.word c f ((mirror v).sample ω) := by
  simp only [Cone.word,Function.comp_apply,reading,h.test,Rigid.sample_apply]

end StressTensor.Cone
end
