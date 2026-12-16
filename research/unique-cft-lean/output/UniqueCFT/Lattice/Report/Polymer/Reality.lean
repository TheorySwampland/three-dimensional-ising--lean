module

public import UniqueCFT.Lattice.Report.Polymer.Signal
public import UniqueCFT.Lattice.Report.Polymer.Ratio
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring

/-! The real perturbation of the finite posterior is exactly a change
of rooted scores and observation likelihoods. -/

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

namespace Frame

variable (F : Frame D s)

def microscope (D : Radial.Step P n w a) (s j : ℕ) (x : Cells P.menu.A s n) :
    ↥(input n j) → P.menu.A :=
  fun i => reader D s i.val (x (owner n i.val))

theorem collect_eq (D : Radial.Step P n w a) (s j : ℕ) (x : Cells P.menu.A s n) :
    collect (reader D s) (input n j) a x = Update.fill (input n j) a (microscope D s j x) := by
  funext i
  by_cases hi : i ∈ input n j <;> simp [collect,Update.fill,hi,microscope]

theorem own_value (D : Radial.Step P n w a) (s : ℕ) (x : Cells P.menu.A s n)
    (k : Site) (i : ↥(cell n k)) :
    reader D s i.val (x (owner n i.val)) = (x k).2 i := by
  have hh (z : Site) (hz : i.val ∈ cell n z) (he : z = k) :
      (x z).2 ⟨i.val,hz⟩ = (x k).2 i := by subst z; rfl
  exact hh _ (owner_mem D.positive i.val) (owner_eq D.positive i.property)

theorem panel_value (D : Radial.Step P n w a) (s : ℕ) (x : Cells P.menu.A s n)
    {k : Site} (hk : k ∈ box j) :
    Radial.Step.table (a := a) n j (microscope D s j x) k = localTable k (x k) := by
  funext i
  let u := Formula.offset n k i
  have hh : u.val ∈ input n j := Update.cell_inputs_subset D.rule D.positive 0 P.menu.mark j
    ((D.rule.mem_inputs _ _ _ _ _).mpr ((owner_eq D.positive u.property).symm ▸ hk))
  change Update.fill (input n j) a (microscope D s j x) u.val = (x k).2 u
  rw [Update.fill,dite_eq_left hh]
  exact own_value D s x k u

def letter (D : Radial.Step P n w a) (v : Radial.Space P.menu.A) : Recipe P.menu.A n :=
  fun t b => (D.logLetter t b v : ℂ)

def delta (v : Radial.Space P.menu.A) (b : Site → P.menu.A) :=
  (Radial.read w b (v-F.W.radial w a) : ℂ)

theorem letter_eq : F.reference = letter D (F.W.radial w a) := rfl

theorem delta_score (j : ℕ) (v : Radial.Space P.menu.A) (x : Cells P.menu.A s n) :
    scoreDelta D j (F.delta v) x =
      (Radial.score w (fun _ => a) (microscope D s j x) (fun _ => a)
        (v-F.W.radial w a) : ℂ) := by
  rw [scoreDelta,collect_eq,Radial.score_source,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hz : ∀ y : Site → P.menu.A, Radial.shift i y 0 = y i := by
    intro y; simp [Radial.shift]
  simp only [increment,probe,delta,Radial.source,Radial.density,hz,sub_apply,
    Complex.ofReal_sub]

theorem letter_exp (D : Radial.Step P n w a) (v : Radial.Space P.menu.A)
    (t : Response.Block.Table n P.menu.A) (b : P.menu.A) :
    Complex.exp (letter D v t b) = ((D.rule.block n (D.gain v) P.menu.mark t).mass b : ℂ) := by
  rw [letter,← Complex.ofReal_exp,Radial.Step.logLetter,Real.exp_log (Law.positive _ _)]

theorem tag_real (D : Radial.Step P n w a) (v : Radial.Space P.menu.A)
    (b : P.menu.A) (z : Cell P.menu.A s n 0) :
    tag a (letter D v) b z =
      (((D.rule.block n (D.gain v) P.menu.mark (localTable 0 z)).mass b /
        (D.rule.block n (D.gain v) P.menu.mark (localTable 0 z)).mass a : ℝ) : ℂ) := by
  rw [tag,Complex.exp_sub,letter_exp,letter_exp,Complex.ofReal_div]

def priorFactor (j : ℕ) (b : Site → P.menu.A) (x : Cells P.menu.A s n) :=
  ∏ k ∈ box j, (D.rule.block n (D.gain (F.W.radial w a)) P.menu.mark
    (localTable k (x k))).mass (b k)

theorem priorFactor_pos (j : ℕ) (b : Site → P.menu.A) (x : Cells P.menu.A s n) :
    0 < F.priorFactor j b x := Finset.prod_pos fun _ _ => Law.positive _ _

def tilt (j : ℕ) (v : Radial.Space P.menu.A) (b : Site → P.menu.A)
    (z : ↥(input n j) → P.menu.A) :=
  Real.exp (Radial.score w (fun _ => a) z (fun _ => a) (v-F.W.radial w a)) * D.prob j b v z

theorem tilt_pos (j : ℕ) (v : Radial.Space P.menu.A) (b : Site → P.menu.A)
    (z : ↥(input n j) → P.menu.A) : 0 < F.tilt j v b z :=
  mul_pos (Real.exp_pos _) (D.prob_pos _ _ _ _)

theorem shifted (j : ℕ) (v : Radial.Space P.menu.A) (b : Site → P.menu.A)
    (x : Cells P.menu.A s n) :
    F.shiftWeight j (F.delta v) (letter D v) b x =
      ((F.tilt j v b (microscope D s j x) / F.priorFactor j b x : ℝ) : ℂ) := by
  rw [shiftWeight,Pi.mul_apply,Pi.mul_apply,F.delta_score,← Complex.ofReal_exp,
    Gate.readings,Complex.exp_sum,tilt,mul_div_assoc,Complex.ofReal_mul]
  apply congrArg (_ * ·)
  unfold priorFactor Radial.Step.prob BlockRule.probability
  rw [← Finset.prod_div_distrib,Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [recipeDelta,F.letter_eq,Complex.exp_sub,letter_exp,letter_exp,Complex.ofReal_div]
  rw [← panel_value D s x hi]
  rfl

end Frame

end UniqueCFT.Report.Polymer
end
