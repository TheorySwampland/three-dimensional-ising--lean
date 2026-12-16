module

public import UniqueCFT.Model.Report.Null.PairAverage
public import UniqueCFT.Lattice.Report.Spatial.CubeInduction
import Mathlib.Tactic.NormNum

/-! The invariant section reduces exactly to the original physical
section. In the real fiber every signed permutation already acts
trivially on the image of a scalar level. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.LevelFamily

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open _root_.UniqueCFT.Radial (scalarLevel level)
open Spatial
open scoped Classical RealInnerProductSpace TensorProduct

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000
set_option maxRecDepth 4000

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    {hμ : IsSubsequentialScalingLimit ν p mesh μ} {hcf : IsConformalField μ Δ}
    {h : Fixed P D.slot μ n D.positive Δ K}
    {hs : Sound D μ Δ good} {hk : Eligible P D.slot μ K}
    {hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K}
    {hL : Local K R} {hr : R < 1/2} {hn : 1 < n}
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] {b : Base A}
    {q : A ⊗[ℝ] Space P.menu.A} {T : Arc.Reading b n P.menu.A}
    (F : LevelFamily hμ hcf h hs hk hf hL hr hn b q T)
    (G : MenuAction Cube.action P.menu)

theorem pairAverage_residue (ho : Odd n) (y : A ⊗[ℝ] ↥(scalarLevel hμ hcf)) :
    coefficient b.residue.toLinearMap (F.pairAverage G y) =
      radialSection hμ hcf hL h.realized 3 (coefficient b.residue.toLinearMap y).val := by
  rw [pairAverage,LinearMap.comp_apply,coefficient_baseChange,F.pair_residue,
    ← realMode_section hμ hcf h hs hk hf hL hr hn 3]
  let v := coefficient b.residue.toLinearMap y
  let X := (realMode hμ hcf h hs hk hf hL hr hn 3).U v.val
  have hl := (levelAction_fixed hμ hcf v.val).mp v.property
  have he : tableSpin P.menu.flip X = X :=
    (realMode_spin hμ hcf h hs hk hf hL hr hn 3 v.val).trans
      (congrArg (realMode hμ hcf h hs hk hf hL hr hn 3).U (hl .parity))
  have hg : ∀ g, Cube.action.reading G.act g X = X := by
    refine Cube.induction ?_ ?_ ?_ ?_
    · refine Subtype.ext (funext fun x => ?_)
      rw [Cube.action.reading_apply,Cube.action.transport_one]
    · exact fun i => (G.axis_section hμ hcf h hs hk hf hL hr hn ho i 3 v.val).trans
        (congrArg (realMode hμ hcf h hs hk hf hL hr hn 3).U (hl (.single i)))
    · exact fun i j hij => (G.exchange_section hμ hcf h hs hk hf hL hr hn ho i j 3 v.val).trans
        (congrArg (realMode hμ hcf h hs hk hf hL hr hn 3).U (hl (.exchange i j hij)))
    intro g k h₁ h₂
    have hh : Cube.action.reading G.act (g*k) X =
        Cube.action.reading G.act k (Cube.action.reading G.act g X) := by
      refine Subtype.ext (funext fun x => ?_)
      rw [Cube.action.reading_apply,Cube.action.reading_apply,Cube.action.reading_apply,
        Cube.action.transport_mul]
    rw [hh,h₁,h₂]
  change G.tableAverage X = X
  have h₂ : (1/2 : ℝ) • (X + tableSpin P.menu.flip X) = X := by
    rw [he,← two_smul ℝ,smul_smul]
    norm_num
  have hc : (Fintype.card Cube : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := Cube)).ne'
  rw [G.tableAverage_apply,h₂]
  simp only [hg,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul,inv_mul_cancel₀ hc,one_smul]

end UniqueCFT.Report.Null.LevelFamily
end
