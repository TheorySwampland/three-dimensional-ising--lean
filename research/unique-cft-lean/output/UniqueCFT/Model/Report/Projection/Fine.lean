module

public import UniqueCFT.Conformal.Radial.Affine
public import UniqueCFT.Lattice.Report.Lift.Definition
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A report after k fine changes of unit is exactly an insertion
at the corresponding translated point of the mesh. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open MeasureTheory Coupling QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Real (exp log)
open Filter

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} {n : ℕ}

theorem sample_fine (hn : 0 < n) (Δ : ℝ) (X : TemperedField) :
    sample Δ (log n) X = Report.Lift.fine n hn Δ X := by
  have hp := Nat.cast_pos (α := ℝ) |>.mpr hn
  simp only [sample,Report.Lift.fine,Real.exp_log hp,show Δ - 3 = -(3-Δ) by ring,
    Real.rpow_neg hp.le,inv_inv]
  rfl

theorem sample_fine_iterate (hn : 0 < n) (Δ : ℝ) (k : ℕ) (X : TemperedField) :
    sample Δ (log ((n^k:ℕ):ℝ)) X = (Report.Lift.fine n hn Δ)^[k] X := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),sample_add,ih,
      sample_fine hn,Function.iterate_succ_apply']

theorem place_fine (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)
    (hn : 0 < n) (k : ℕ) (j : Site) (g : Ambient μ) :
    place hμ hs (latticePoint ((n^k:ℕ):ℝ)⁻¹ j) ((n^k:ℕ):ℝ)⁻¹ g =ᵐ[μ.toMeasure]
      fun X => g (shift (latticePoint 1 j) ((Report.Lift.fine n hn Δ)^[k] X)) := by
  let N := ((n^k:ℕ):ℝ)
  have hN : 0 < N := by unfold N; positivity
  have he : latticePoint N⁻¹ j = exp (-log N) • latticePoint 1 j := by
    funext i
    rw [Real.exp_neg,Real.exp_log hN]
    simp [latticePoint]
  rw [place_apply,Real.log_inv,neg_neg,he,← move_shift]
  refine ((move_ae hs (log N) _).trans ((sample_preserving hs (log N)).quasiMeasurePreserving.ae_eq_comp
    (shift_ae hμ _ g))).trans ?_
  exact Eventually.of_forall fun X => congrArg (fun Y => g (shift (latticePoint 1 j) Y))
    (sample_fine_iterate hn Δ k X)

end UniqueCFT.Radial
end
