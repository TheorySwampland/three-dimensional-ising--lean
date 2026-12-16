module

public import UniqueCFT.Lattice.Report.Insertion.Truncate
public import UniqueCFT.Lattice.Report.Speed.Bracket
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! One true derivative produces a density with a geometric expansion
in finite layers. The same geometric rate controls both the layer
size and the error after summing the brackets in the radial norm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D Radial Filter
open scoped Classical

namespace Projection

variable {A : Type} [Fintype A] {w : Weight} {r C : ℝ}
    {f : (Site → A) → ℝ}

theorem Decay.layers (hf : Decay r C f) (hw : w.value^2*r < 1) (a : A) :
    ∃ V : ℕ → (Site → A) → ℝ, ∃ B γ : ℝ, 0 ≤ B ∧ 0 ≤ γ ∧ γ < 1 ∧
      (∀ m, Reads (box m) (V m)) ∧ (∀ m y, |V m y| ≤ B*γ^m) ∧
      ∀ l, ‖bracket w a f - ∑ m ∈ Finset.range l, bracket w a (V m)‖ ≤ B*γ^l := by
  have hr := hf.pos
  have h₀ := w.pos
  have h₁ : r < 1/w.value^2 := (lt_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])
  obtain ⟨s,hrs,hw'⟩ := exists_between (lt_min hf.lt h₁)
  obtain ⟨hs,hws⟩ := lt_min_iff.mp hw'
  have hw'' : w.value^2*s < 1 := by rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).mp hws
  have hp := hr.trans hrs
  have hc := hf.nonneg
  let B := max (2*C) (cost w s * (2*C))
  have hB : 2*C ≤ B := le_max_left _ _
  have hq : r ≤ r/s := le_div_self hr.le hp hs.le
  refine ⟨piece a f,B,r/s,(by positivity : 0 ≤ 2*C).trans hB,by positivity,
    (div_lt_one hp).mpr hrs,piece_reads a f,fun m y => ?_,fun l => ?_⟩
  · have hu : r^(m+1) ≤ r^m := pow_le_pow_of_le_one hr.le hf.lt.le (Nat.le_succ m)
    refine (abs_sub _ _).trans ((add_le_add (hf.tail_size a m y)
      (hf.tail_size a (m+1) y)).trans ?_)
    have he : C*r^m + C*r^(m+1) ≤ 2*C*r^m := by
      linarith only [mul_le_mul_of_nonneg_left hu hc]
    exact he.trans (mul_le_mul hB (pow_le_pow_left₀ hr.le hq m) (by positivity)
      ((by positivity : 0 ≤ 2*C).trans hB))
  · apply (hf.truncated hrs hs hw'' a l).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

theorem bracket_finite {I : Type} (v : I → (Site → A) → ℝ) (f : (Site → A) → ℝ)
    {B : ℝ} (hv : ∀ i, Decay r B (v i)) (hf : Decay r C f)
    (hw : w.value^2*r < 1) (a : A) (S : Finset I) :
    ∃ g : (Site → A) → ℝ, ∃ D, Decay r D g ∧
      (∑ i ∈ S, bracket w a (v i)) + bracket w a f = bracket w a g := by
  induction S using Finset.induction_on with
  | empty => exact ⟨f,C,hf,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨g,D,hg,he⟩ := ih
    refine ⟨v i + g,B+D,(hv i).add hg,?_⟩
    rw [Finset.sum_insert hi,add_assoc,he,(hv i).bracket_add hg hw a]

end Projection

namespace Radial.Step

open Response.Block Projection

theorem derivative_layers (w : Weight) (hw : w.value^8 * (3/4) < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
      {a : P.menu.A} (D : Step P n w a) (B : BlockMap P n w a D.slot D.parameter)
      {u : Space P.menu.A}, u ∈ B.domain → ∀ x : Space P.menu.A,
        ∃ V : ℕ → (Site → P.menu.A) → ℝ, ∃ C γ : ℝ, 0 ≤ C ∧ 0 ≤ γ ∧ γ < 1 ∧
          (∀ m, Reads (box m) (V m)) ∧ (∀ m y, |V m y| ≤ C*γ^m) ∧
          ∀ l, ‖D.derivativeLimit u x - ∑ m ∈ Finset.range l, bracket w a (V m)‖ ≤ C*γ^l := by
  have hw' := cube_rate w hw
  filter_upwards [derivative_bracket w hw,source_inputs_decay w hw',
    response_inputs_decay w hw'] with n he hs hr
  intro ν p P a D B u hu x
  have hu' : u ∈ D.inputs := by rwa [D.inputs_eq_domain B]
  obtain ⟨_,_,hf⟩ := hs
  obtain ⟨_,_,hg⟩ := hr D
  obtain ⟨g,_,hd,hb⟩ := bracket_finite
    (fun k : Index n => D.reverse u (source w a x k.val))
    (fun y => D.reverse u (D.response y u x 0) y)
    (hf D hu' x) (hg hu' x) w.cube_decay a Finset.univ
  rw [he D B hu x,hb]
  exact hd.layers w.cube_decay a

end Radial.Step
end UniqueCFT.Report
end
