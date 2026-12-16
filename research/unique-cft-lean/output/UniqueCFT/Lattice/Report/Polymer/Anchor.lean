module

public import UniqueCFT.Lattice.Report.Polymer.Reality
public import UniqueCFT.Lattice.Report.Polymer.Tracks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The requested letter and the anchor are two different numerators
over the same prior. The prior depends on pinned outer data, but does
not change when evaluating the other numerator. -/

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

theorem Density.observation_quotient {A : Type} {H : Site → Type} [∀ i, Fintype (H i)]
    (v : Density A H) {I : Finset Site} (hi : 0 ∈ I)
    (g : A → H 0 → ℂ) (b : Site → A) (x : HiddenState H) :
    v.observation I g b x = total I (fun z => v b z * g (b 0) (z 0)) x / total I (v b) x := by
  rw [Density.observation,total_erase hi,Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  have he (u v : HiddenState H) (h : ∀ j, j ∉ I.erase 0 → u j = v j) :
      g (b 0) (u 0) = g (b 0) (v 0) := congrArg _ (h 0 (Finset.notMem_erase _ _))
  rw [Density.field,total_factor _ _ he,Function.update_self,div_mul_eq_mul_div]
  rfl

namespace Frame

variable (F : Frame D s) (j : ℕ) (v : Radial.Space P.menu.A)
    (b : Site → P.menu.A)

def substitute {A : Type} (a : A) (b : Site → A) := Function.update b 0 a

def fraction (D : Radial.Step P n w a) (v : Radial.Space P.menu.A)
    (b : Site → P.menu.A) (x : Cell P.menu.A s n 0) :=
  (D.rule.block n (D.gain v) P.menu.mark (localTable 0 x)).mass (b 0) /
  (D.rule.block n (D.gain v) P.menu.mark (localTable 0 x)).mass a

theorem fraction_lower (D : Radial.Step P n w a) (v : Radial.Space P.menu.A)
    (b : Site → P.menu.A) (x : Cell P.menu.A s n 0) :
    P.menu.floor ≤ fraction D v b x := by
  let p := D.rule.block n (D.gain v) P.menu.mark (localTable 0 x)
  rw [fraction,le_div_iff₀ (p.positive a)]
  exact (mul_le_of_le_one_right P.menu.pos.le (p.le_one a)).trans (D.rule.block_lower _ _ _ _ _)

theorem tilt_change (x : Cells P.menu.A s n) :
    F.tilt j v (substitute a b) (microscope D s j x) * fraction D v b (x 0) =
      F.tilt j v b (microscope D s j x) := by
  let B := fun k => D.rule.block n (D.gain v) P.menu.mark (localTable k (x k))
  have he (c : Site → P.menu.A) :
      D.prob j c v (microscope D s j x) = ∏ k ∈ box j, (B k).mass (c k) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [show B k = D.rule.block n (D.gain v) P.menu.mark
      (Radial.Step.table (a := a) n j (microscope D s j x) k) by rw [panel_value D s x hk]]
    rfl
  have hf : ∏ k ∈ (box j).erase 0, (B k).mass (substitute a b k) =
      ∏ k ∈ (box j).erase 0, (B k).mass (b k) :=
    Finset.prod_congr rfl fun _ hk => congrArg _ (Function.update_of_ne
      (Finset.mem_erase.mp hk).1 _ _)
  rw [tilt,tilt,he,he,← Finset.prod_erase_mul _ _ (origin_mem j),hf,
    ← Finset.prod_erase_mul _ (fun k => (B k).mass (b k)) (origin_mem j)]
  have hh : fraction D v b (x 0) = (B 0).mass (b 0)/(B 0).mass a := rfl
  rw [hh,show substitute a b 0 = a from Function.update_self _ _ _,mul_assoc,
    mul_assoc, mul_div_cancel₀ _ ((B 0).positive _).ne']

def fixedPrior (x : Cells P.menu.A s n) :=
  F.system.mass (box (j+3)) (substitute a b) (F.system.pins ∅ x) /
    F.priorFactor j (substitute a b) x

def paired (c : Site → P.menu.A) (x : Cells P.menu.A s n) :=
  F.fixedPrior j b x * F.tilt j v c (microscope D s j x)

theorem paired_pos (c : Site → P.menu.A) (x : Cells P.menu.A s n) :
    0 < F.paired j v b c x :=
  mul_pos (div_pos (F.system.mass_pos _ _ _) (F.priorFactor_pos _ _ _)) (F.tilt_pos _ _ _ _)

theorem paired_change (x : Cells P.menu.A s n) :
    F.paired j v b (substitute a b) x * fraction D v b (x 0) = F.paired j v b b x := by
  rw [paired,mul_assoc,F.tilt_change,paired]

theorem paired_model (x : Cells P.menu.A s n) :
    F.model j (F.delta v) (letter D v) (substitute a b) x =
      (F.paired j v b (substitute a b) x : ℂ) := by
  have hb : F.base j (substitute a b) x =
      (F.system.mass (box (j+3)) (substitute a b) (F.system.pins ∅ x) : ℂ) := rfl
  rw [model,Pi.mul_apply,Pi.mul_apply,F.shifted,hb,paired,fixedPrior,← Complex.ofReal_mul]
  exact congrArg Complex.ofReal (by ring)

def sectionMass (c : Site → P.menu.A) (x : Cells P.menu.A s n) :=
  ∑ z : Patch (Cell P.menu.A s n) (box j), F.paired j v b c (fill x z)

theorem sectionMass_pos (c : Site → P.menu.A) (x : Cells P.menu.A s n) :
    0 < F.sectionMass j v b c x :=
  Finset.sum_pos (fun _ _ => F.paired_pos _ _ _ _ _) ⟨fun i => x i.val,Finset.mem_univ _⟩

theorem output_eq (x : Cells P.menu.A s n) :
    F.output j (F.delta v) (letter D v) b x =
      ((F.sectionMass j v b b x / F.sectionMass j v b (substitute a b) x : ℝ) : ℂ) := by
  rw [output,Density.observation_quotient _ (origin_mem j),Complex.ofReal_div]
  have ht (z : Cell P.menu.A s n 0) : tag a (letter D v) (b 0) z = (fraction D v b z:ℂ) :=
    tag_real D v (b 0) z
  have hr : Function.update b 0 a = substitute a b := rfl
  simp only [total,hr,ht,F.paired_model,← Complex.ofReal_mul,F.paired_change,sectionMass,
    Complex.ofReal_sum]

theorem output_lower (x : Cells P.menu.A s n) :
    P.menu.floor ≤ (F.output j (F.delta v) (letter D v) b x).re := by
  rw [output_eq,Complex.ofReal_re,le_div_iff₀ (F.sectionMass_pos _ _ _ _ _),mul_comm]
  rw [sectionMass,Finset.sum_mul]
  refine Finset.sum_le_sum fun z _ => ?_
  exact (mul_le_mul_of_nonneg_left (fraction_lower D v b ((fill x z) 0))
    (F.paired_pos j v b (substitute a b) (fill x z)).le).trans_eq (F.paired_change _ _ _ _)

end Frame

end UniqueCFT.Report.Polymer
end
