module

public import UniqueCFT.Lattice.Report.Polymer.Frame
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Changing the central displayed letter is a bounded observation of
one hidden state. This gives the normalized ratio and its uniform
control in the complex perturbation ball. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer

open QFTModel.Ising3D Filter
open Response.Block (owner owner_mem owner_eq)
open Seam (cell)
open Entropy (Pattern)
open Radial.Step (input)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le latticeRadius)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n j k : ℕ} {w : Radial.Weight} {a : P.menu.A}
    {D : Radial.Step P n w a} {r C δ ε : ℝ} {I J T : Finset Site}

def ratioBound (P : Protocol ν p) := Real.exp 2 / P.menu.floor

def displayBound (P : Protocol ν p) := budget * (radius^8 * ratioBound P)

theorem ratioBound_pos (P : Protocol ν p) : 0 < ratioBound P :=
  div_pos (Real.exp_pos _) P.menu.pos

theorem displayBound_pos (P : Protocol ν p) : 0 < displayBound P :=
  mul_pos (zero_lt_one.trans budget_gt)
    (mul_pos (pow_pos (zero_lt_one.trans radius_gt) _) (ratioBound_pos P))

theorem around_origin (j : ℕ) : around 0 j = box j := by
  ext i
  rw [mem_around,sub_zero]
  exact mem_box_iff_latticeRadius_le.symm

theorem origin_mem (j : ℕ) : (0:Site) ∈ box j :=
  mem_box_iff_latticeRadius_le.mpr
    ((ConstructiveQFT.Model.Ising3D.ScalingLimit.latticeRadius_eq_zero.mpr rfl).le.trans
      (Nat.zero_le j))

namespace Frame

variable (F : Frame D s) {f : (Site → P.menu.A) → ℂ} {g : Recipe P.menu.A n}

def initial {A : Type} (a : A) (s n : ℕ) : Cells A s n := fun _ => (fun _ => false,fun _ => a)

def tag {A : Type} (a : A) (g : Recipe A n) (b : A) (z : Cell A s n 0) :=
  Complex.exp (g (localTable 0 z) b - g (localTable 0 z) a)

def output (j : ℕ) (f : (Site → P.menu.A) → ℂ) (g : Recipe P.menu.A n)
    (x : Site → P.menu.A) (z : Cells P.menu.A s n) :=
  (F.model j f g).observation (box j) (fun _ => tag a g (x 0)) (Function.update x 0 a) z

def atOrigin (j : ℕ) (f : (Site → P.menu.A) → ℂ) (g : Recipe P.menu.A n)
    (x : Site → P.menu.A) := F.output j f g x (initial a s n)

theorem tag_bound (hg : ∀ t b, ‖g t b - F.reference t b‖ ≤ 1)
    (b : P.menu.A) (z : Cell P.menu.A s n 0) : ‖tag a g b z‖ ≤ ratioBound P := by
  let t := localTable 0 z
  let m := D.rule.block n (D.gain (F.W.radial w a)) P.menu.mark t
  have he (c : P.menu.A) : |(g t c).re - Real.log (m.mass c)| ≤ 1 :=
    (Complex.abs_re_le_norm (g t c - F.reference t c)).trans (hg t c)
  have hh : (g t b - g t a).re ≤ 2 + (Real.log (m.mass b) - Real.log (m.mass a)) := by
    rw [Complex.sub_re]
    linarith only [(abs_le.mp (he b)).2,(abs_le.mp (he a)).1]
  rw [tag,Complex.norm_exp]
  refine (Real.exp_le_exp.mpr hh).trans ?_
  rw [Real.exp_add,Real.exp_sub,Real.exp_log (m.positive b),Real.exp_log (m.positive a),
    ratioBound,← mul_div_assoc]
  exact div_le_div₀ (Real.exp_pos _).le (mul_le_of_le_one_right (Real.exp_pos _).le (m.le_one b))
    P.menu.pos (D.rule.block_lower _ _ _ _ _)

set_option maxHeartbeats 700000 in
theorem signal (j : ℕ) (hb : Gate.Built (F.shiftWeight j f g) C) (hc : C ≤ gap/8)
    (hg : ∀ t b, ‖g t b - F.reference t b‖ ≤ 1) :
    (F.model j f g).Regular (box j) radius budget ∧
    Controlled radius (F.atOrigin j f g) (displayBound P) ∧
    ∀ x u v, ‖F.output j f g x u - F.output j f g x v‖ ≤
      4 * displayBound P * (1/radius)^j := by
  obtain ⟨ι,G,U,hl,hv,he⟩ := hb.admit hc
  have hs : Density.Supported (box (j+3)) (F.base j) := F.system.density_supported _
  have hh := F.base_reference j
  have hr : (F.model j f g).Regular (box j) radius budget := by
    rw [model,he]
    exact Gate.regular a (initial a s n) hs hh hl hv
  refine ⟨hr,?_,?_⟩
  · have h₀ := hr.fields _ (Finset.Subset.refl _) 0 (origin_mem j)
    have ha := h₀.precompose (fun x => Function.update x 0 a)
      (fun x y i hi => by by_cases h : i = 0 <;> simp [h,hi])
    have hb' := ha.reading (zero_le_one.trans radius_gt.le) (initial a s n)
      (tag a g) (ratioBound_pos P).le (F.tag_bound hg)
    unfold atOrigin output Density.observation displayBound
    exact hb'
  · intro x u v
    rw [output,output,model,he]
    exact Gate.boundary a hh hs hl hv (around_origin j).subset (fun _ => tag a g (x 0))
      (ratioBound_pos P).le (fun _ => F.tag_bound hg _) _ u v

end Frame

end UniqueCFT.Report.Polymer
end
