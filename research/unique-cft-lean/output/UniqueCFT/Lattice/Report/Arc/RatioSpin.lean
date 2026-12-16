module

public import UniqueCFT.Lattice.Report.Arc.Transmit
public import UniqueCFT.Lattice.Report.Projection.ReadPull

/-! Averaging the spin flip of a density recovers the reversal
projection on rooted ratios. Invariant marks take the original
value even when the input density has not yet been symmetrized. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Projection
open Radial (Space Weight)
open scoped TensorProduct

variable {Y A H : Type} [CommRing A] [Algebra ℝ A] [AddCommGroup H]
    [Module A H] [Module ℝ H] [IsScalarTower ℝ A H]

def spinAverage (φ : Y → Y) (V : Local A Y) :=
  (1/2 : ℝ) • (V + (tableSpin φ).baseChange A V)

theorem change_average (φ : Y → Y) (V : Local A Y) (l : A →ₗ[ℝ] ℝ)
    (a : Y) (i : Site) (x : Site → Y) :
    change a (coefficient l (spinAverage φ V)).val i x = (1/2 : ℝ) •
      (change a (coefficient l V).val i x + (change a (coefficient l V).val i (φ ∘ x) -
        change a (coefficient l V).val i (φ ∘ Function.update x 0 a))) := by
  have hh : Function.update (φ ∘ Function.update x 0 a) 0 a = Function.update (φ ∘ x) 0 a := by
    rw [Recoding.update_turn,Function.update_idem]
  simp only [spinAverage,change,map_smul,map_add,coefficient_baseChange,
    Submodule.coe_smul,Submodule.coe_add,Pi.smul_apply,Pi.add_apply,tableSpin_apply,
    hh,sub_sub_sub_cancel_right,←smul_sub,add_sub_add_comm]
  rfl

theorem marked_average {L : Local A Y →ₗ[A] H} {φ : Y → Y}
    (hs : ∀ v, L ((tableSpin φ).baseChange A v) = L v) (V : Local A Y) :
    L (spinAverage φ V) = L V := by
  rw [spinAverage,LinearMap.map_smul_of_tower,map_add,hs,←two_smul ℝ,smul_smul]
  norm_num

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {w : Weight} {a : P.menu.A} {V : Local A P.menu.A} {q : A ⊗[ℝ] Space P.menu.A}

set_option synthInstance.maxHeartbeats 120000 in
theorem Ratio.rotate (h : Ratio w a V q) :
    Ratio w a (spinAverage P.menu.flip V) ((symmetry P w a).toLinearMap.baseChange A q) := by
  intro l x
  simp only [coefficient_baseChange,ContinuousLinearMap.coe_coe,read_symmetry,change_average]
  exact ((h l x).add ((h l _).sub (h l _))).const_smul _

set_option synthInstance.maxHeartbeats 120000 in
theorem Ratio.marked_rotate [FiniteDimensional ℝ A] {L : Local A P.menu.A →ₗ[A] H}
    (h : Ratio w a V q) (hL : L (unit A P.menu.A) = 0)
    (ht : ∀ i v, L (shiftA A P.menu.A i v) = L v)
    (hs : ∀ v, L ((tableSpin P.menu.flip).baseChange A v) = L v) :
    marked w a L ((symmetry P w a).toLinearMap.baseChange A q) = marked w a L q := by
  rw [h.rotate.descend hL ht,h.descend hL ht,marked_average hs]

end UniqueCFT.Report.Arc
end
