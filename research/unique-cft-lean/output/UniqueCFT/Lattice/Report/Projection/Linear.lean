module

public import UniqueCFT.Lattice.Report.Projection.Bracket

/-! Algebraic laws of the translated insertion. Translation invariance
itself follows by changing the summation variable, independently of
the chosen decay bounds. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Projection

open Radial QFTModel.Ising3D
open scoped Classical

variable {A : Type} [Fintype A] {w : Weight} {r C D : ℝ}
    {f g : (Site → A) → ℝ}

theorem bracket_shift (w : Weight) (a : A) (f : (Site → A) → ℝ) (i : Site) :
    bracket w a (f ∘ shift i) = bracket w a f := by
  have he : total a (f ∘ shift i) = total a f := by
    funext x
    rw [total,total,← (Equiv.addRight i).tsum_eq (fun j => change a f j x)]
    have hh (j : Site) (u : Site → A) : shift i (shift j u) = shift (j+i) u := by
      funext k
      rw [shift,shift,shift,add_assoc]
    exact tsum_congr fun j => by simp [change,hh]
  have hl : levels w a (f ∘ shift i) = levels w a f := by
    funext n y
    rw [levels,levels,he]
  simp only [bracket,hl]

namespace Decay

variable (hf : Decay r C f) (hg : Decay r D g)

include hf

omit [Fintype A] in
theorem add (hg : Decay r D g) : Decay r (C+D) (f+g) := by
  refine ⟨hf.pos,hf.lt,add_nonneg hf.nonneg hg.nonneg,fun x =>
    (abs_add_le _ _).trans (add_le_add (hf.bound x) (hg.bound x)),?_⟩
  intro n x y hxy
  rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hf.vary n x y hxy) (hg.vary n x y hxy))

omit [Fintype A] in
theorem smul (c : ℝ) : Decay r (|c| * C) (c • f) := by
  refine ⟨hf.pos,hf.lt,mul_nonneg (abs_nonneg _) hf.nonneg,fun x => ?_,?_⟩
  · rw [Pi.smul_apply,smul_eq_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (hf.bound x) (abs_nonneg _)
  intro n x y hxy
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,← mul_sub,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.vary n x y hxy) (abs_nonneg _)

theorem bracket_add (hg : Decay r D g) (hw : w.value^2*r < 1) (a : A) :
    bracket w a (f+g) = bracket w a f + bracket w a g := by
  have he : total a (f+g) = total a f + total a g := by
    funext x
    rw [Pi.add_apply,total,total,total,
      ← (hf.change_summable a x).tsum_add (hg.change_summable a x)]
    exact tsum_congr fun _ => by simp only [change,Pi.add_apply,add_sub_add_comm]
  apply lp.ext
  funext n y
  change bracket w a (f+g) n y = bracket w a f n y + bracket w a g n y
  rw [(hf.add hg).bracket_apply hw,hf.bracket_apply hw,hg.bracket_apply hw,he]
  cases n <;> simp only [layer,Pi.add_apply,add_sub_add_comm,mul_add]

set_option synthInstance.maxHeartbeats 100000 in
theorem bracket_smul (hw : w.value^2*r < 1) (a : A) (c : ℝ) :
    bracket w a (c • f) = c • bracket w a f := by
  have he : total a (c • f) = c • total a f := by
    funext x
    rw [Pi.smul_apply,smul_eq_mul,total,total,← tsum_mul_left]
    exact tsum_congr fun _ => by simp only [change,Pi.smul_apply,smul_eq_mul,mul_sub]
  apply lp.ext
  funext n y
  change bracket w a (c • f) n y = c * bracket w a f n y
  rw [(hf.smul c).bracket_apply hw,hf.bracket_apply hw,he]
  cases n <;> simp only [layer,Pi.smul_apply,smul_eq_mul,← mul_sub,mul_left_comm _ c]

end Decay
end UniqueCFT.Report.Projection
end
