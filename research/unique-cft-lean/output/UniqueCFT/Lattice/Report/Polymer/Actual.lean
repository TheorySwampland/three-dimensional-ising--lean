module

public import UniqueCFT.Lattice.Report.Polymer.Pinned
public import UniqueCFT.Lattice.Report.Polymer.Log
public import UniqueCFT.Lattice.Report.Polymer.Restriction
public import UniqueCFT.Lattice.Report.Radial.Limit
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! All allowed instruments lie in a common strictly weighted
polymer ball. Its image under every weaker radial realization is
compact and contains the complete closed set of actual states. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer

open QFTModel.Ising3D Set Filter
open Radial (Weight)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {D : ℕ} {r s C : ℝ}

theorem actual (P : Protocol ν p) :
    ∃ s C : ℝ, 1 < s ∧ 0 < C ∧ ∀ D, ∀ W : Allowed P D, ∀ a : P.menu.A,
      Controlled s (fun x => (W.q a x : ℂ)) C := by
  obtain ⟨s,C,hs,_,hC,hlog⟩ := Controlled.log_bound radius_gt
    (half_pos P.menu.pos) (ratioCost_pos P)
  refine ⟨s,C,hs,hC,?_⟩
  intro D W a
  let f := fun x => ((W.conditional 0 x).mass a / (W.conditional 0 x).mass (x 0))
  have hp (x) : 0 < f x := div_pos ((W.conditional 0 x).positive _) ((W.conditional 0 x).positive _)
  have hl (x) : P.menu.floor/2 ≤ f x :=
    (W.conditional_lower 0 x a).trans (le_div_self ((W.conditional 0 x).positive _).le ((W.conditional 0 x).positive _)
      ((W.conditional 0 x).le_one _))
  have hu := (hlog P.menu.A a (fun x => (f x : ℂ)) (ratio_controlled W a)
    (fun x => hl x)).neg
  have he : -(fun x => Complex.log (f x : ℂ)) = (fun x => (W.q a x : ℂ)) := by
    funext x
    rw [Pi.neg_apply,← Complex.ofReal_log (hp x).le,← Complex.ofReal_neg]
    apply congrArg Complex.ofReal
    dsimp only [f]
    rw [Allowed.q,Law.logRatio_sub,Real.log_div ((W.conditional 0 x).positive a).ne'
      ((W.conditional 0 x).positive (x 0)).ne',neg_sub]
  rwa [he] at hu

set_option synthInstance.maxHeartbeats 100000 in
theorem states (h : ∀ D, ∀ W : Allowed P D, ∀ a : P.menu.A,
      Controlled s (fun x => (W.q a x : ℂ)) C)
    (r : ℝ) [Fact (1 < r)] (hrs : r < s) (w : Weight) (hw : w.value < r) (a : P.menu.A) :
    P.states w a ⊆ RealSpace.embedding a w hw ''
      {z : RealSpace P.menu.A r | Controlled s (fun x => (RealSpace.read r x z : ℂ)) C} := by
  have hk := RealSpace.compact (A := P.menu.A) hrs C
  refine closure_minimal ?_ (hk.image (RealSpace.embedding a w hw).continuous).isClosed
  rintro _ ⟨d,W,rfl⟩
  have hh := (h d W a).smaller (zero_le_one.trans (Space.lower r)) hrs.le
  refine ⟨hh.realLift,h d W a,?_⟩
  apply lp.ext
  funext n y
  rw [RealSpace.embedding_apply,Allowed.radial_apply]
  rfl

theorem actual_states (P : Protocol ν p) :
    ∃ s C : ℝ, 1 < s ∧ 0 < C ∧ ∀ r : ℝ, ∀ [Fact (1 < r)], r < s →
      ∀ w : Weight, ∀ hw : w.value < r, ∀ a : P.menu.A,
        P.states w a ⊆ RealSpace.embedding a w hw ''
          {z : RealSpace P.menu.A r | Controlled s (fun x => (RealSpace.read r x z : ℂ)) C} := by
  obtain ⟨s,C,hs,hC,h⟩ := actual P
  exact ⟨s,C,hs,hC,states h⟩

end UniqueCFT.Report.Polymer
end
