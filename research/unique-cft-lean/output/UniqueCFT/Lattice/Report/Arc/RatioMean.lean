module

public import UniqueCFT.Lattice.Report.Arc.RatioRelabel
public import UniqueCFT.Lattice.Report.Spatial.Relabel
public import UniqueCFT.Lattice.Report.Null.Parity

/-! Average the microscopic density over the actual finite spatial
group and spin reversal. Since all translated differences have the
same prescribed value, this changes neither the ratio nor the state. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Spatial
open Radial (Weight Space)
open scoped Classical TensorProduct

variable {A Y G : Type} [CommRing A] [Algebra ℝ A] [Group G] [Fintype G]
    {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {w : Weight} {a : P.menu.A} {V : Local A P.menu.A} {q : A ⊗[ℝ] Space P.menu.A}
    {D : Action G}

private theorem flip_average {φ : Y → Y} (h : Function.Involutive φ) (W : Local A Y) :
    (tableSpin φ).baseChange A (spinAverage φ W) = spinAverage φ W := by
  have hh : (tableSpin φ).baseChange A ((tableSpin φ).baseChange A W) = W := by
    induction W using TensorProduct.inductionOn with
    | tmul c f => rw [LinearMap.baseChange_tmul,LinearMap.baseChange_tmul,tableSpin_twice h]
    | add x y hx hy => rw [map_add,map_add,hx,hy]
  rw [spinAverage,LinearMap.map_smul_of_tower,map_add,hh,add_comm]

private theorem two_actions (M : MenuAction D P.menu) (g k : G) (U : Local A P.menu.A) :
    (D.reading M.act g).baseChange A ((D.reading M.act k).baseChange A U) =
      (D.reading M.act (k*g)).baseChange A U := by
  have h (f : ↥(localized P.menu.A)) :
      D.reading M.act g (D.reading M.act k f) = D.reading M.act (k*g) f := by
    refine Subtype.ext (funext fun x => ?_)
    rw [D.reading_apply,D.reading_apply,D.reading_apply,D.transport_mul]
  induction U using TensorProduct.inductionOn with
  | tmul c f =>
    rw [LinearMap.baseChange_tmul,LinearMap.baseChange_tmul,LinearMap.baseChange_tmul,h]
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 600000

theorem Ratio.average (h : Ratio w a V q) (M : MenuAction D P.menu)
    (hs : (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w q)
    (hg : ∀ g, (D.relabel M.act g).SymmetricRing w q) :
    ∃ V', Ratio w a V' q ∧ V' = (tableSpin P.menu.flip).baseChange A V' ∧
      ∀ g, V' = (D.reading M.act g).baseChange A V' := by
  let U := spinAverage P.menu.flip V
  let W := fun g => (D.reading M.act g).baseChange A U
  have hw (g) : Ratio w a (W g) q := (h.spin_average hs).relabel (r := D.relabel M.act g) (hg g)
  refine ⟨_,Ratio.group_mean hw,?_,?_⟩
  · have hh (g) : (tableSpin P.menu.flip).baseChange A (W g) = W g := by
      have hc := base_section A (S := D.reading M.act g) (T := D.reading M.act g)
        (U := tableSpin P.menu.flip) (M.reading_spin g) U
      rw [show (tableSpin P.menu.flip).baseChange A U = U from flip_average P.menu.involutive V] at hc
      exact hc.symm
    rw [LinearMap.map_smul_of_tower,map_sum]
    exact congrArg ((Fintype.card G:ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun g _ => (hh g).symm)
  intro g
  rw [LinearMap.map_smul_of_tower,map_sum]
  apply congrArg ((Fintype.card G:ℝ)⁻¹ • ·)
  symm
  exact Fintype.sum_equiv (Equiv.mulRight g) _ _ fun k => two_actions M g k U

end UniqueCFT.Report.Arc
end
