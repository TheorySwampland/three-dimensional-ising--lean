module

public import UniqueCFT.Lattice.Report.Lift.Direction
public import UniqueCFT.Lattice.Report.Lift.Realized
public import UniqueCFT.Field.Parity
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
import Mathlib.Tactic.Linarith

/-! Signed changes of one local kernel. Averaging with the simultaneous
spin and letter reversal produces an admissible tangent direction.
The observables used to differentiate the finite observation law have
a uniform L² bound from the strictly positive letter floor. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Projection

open QFTModel.Ising3D QFTInfra.Foundation MeasureTheory Filter Coupling Lift
open QFTModel.Ising3D.QuantumFieldTheory
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {i : P.menu.I}
    {μ : FieldLaw} {n : ℕ} {hn : 0 < n} {Δ : ℝ} {K : Kernel P.menu.A}

abbrev region (P : Protocol ν p) (i : P.menu.I) : Set (Point 2) :=
  Metric.ball 0 (P.menu.radius i)

structure Signed (P : Protocol ν p) (i : P.menu.I) where
  val : P.menu.A → TemperedField → ℝ
  localAt : ∀ y, Measurable[localField (region P i)] (val y)
  bounded : ∃ C : ℝ, ∀ y X, |val y X| ≤ C
  zero : ∀ X, ∑ y, val y X = 0

def signed (L : Direction P i) : Signed P i := ⟨L.val,L.localAt,L.bounded,L.zero⟩

theorem neg_local (V : Set (Point 2)) :
    @Measurable TemperedField TemperedField (localField V) (localField V) Neg.neg := by
  let _ : MeasurableSpace TemperedField := localField V
  apply measurable_localField
  intro f hf hs
  exact (measurable_eval hf hs).neg

theorem neg_preserving {a : ℕ → ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) :
    MeasurePreserving (fun X => -X) μ.toMeasure μ.toMeasure := by
  have hf := congrArg ProbabilityMeasure.toMeasure
    (show μ = _ from spin_flip_of_scaling_limit hμ)
  rw [ProbabilityMeasure.toMeasure_map] at hf
  have he : (fun X : TemperedField => (-1:ℝ) • X) = (fun X => -X) :=
    funext fun X => neg_one_smul ℝ X
  rw [he] at hf
  exact ⟨measurable_neg,hf.symm⟩

namespace Signed

variable (L : Signed P i)

def sym : Direction P i where
  val y X := (L.val y X + L.val (P.menu.flip y) (-X)) / 2
  localAt y := ((L.localAt y).add ((L.localAt _).comp (neg_local _))).div_const _
  bounded := by
    obtain ⟨C,hC⟩ := L.bounded
    refine ⟨C,fun y X => ?_⟩
    rw [abs_div,abs_of_pos (by norm_num : 0 < (2:ℝ)),div_le_iff₀ (by norm_num),mul_two]
    exact (abs_add_le _ _).trans (add_le_add (hC _ _) (hC _ _))
  zero := by
    intro X
    have he : ∑ y, L.val (P.menu.flip y) (-X) = ∑ y, L.val y (-X) :=
      Equiv.sum_comp (P.menu.involutive.toPerm) (fun y => L.val y (-X))
    rw [← Finset.sum_div,Finset.sum_add_distrib,L.zero,he,L.zero]
    norm_num
  flip := by
    intro y X
    rw [P.menu.involutive,neg_neg,add_comm]

variable (h : Fixed P i μ n hn Δ K)

def scoreFn (K : Kernel P.menu.A) (y : P.menu.A) (X : TemperedField) : ℝ :=
  L.val y X / (K X).mass y

include h in
theorem score_local (y : P.menu.A) :
    Measurable[localField (region P i)] (L.scoreFn K y) := by
  obtain ⟨r,_,hr,hL⟩ := h.support
  exact (L.localAt y).div ((hL y).mono
    (localField_mono (Metric.ball_subset_ball hr.le)) le_rfl)

include h in
theorem score_le (y : P.menu.A) (X : TemperedField) :
    |L.scoreFn K y X| ≤ P.menu.floor⁻¹ * |L.val y X| := by
  rw [scoreFn,abs_div,abs_of_pos ((K X).positive y),inv_mul_eq_div]
  exact div_le_div_of_nonneg_left (abs_nonneg _) P.menu.pos (h.lower X y)

include h in
theorem score_mem (y : P.menu.A) : MemLp (L.scoreFn K y) 2 μ.toMeasure := by
  obtain ⟨C,hC⟩ := L.bounded
  refine MemLp.of_bound ((L.score_local h y).mono (localField_le _) le_rfl).aestronglyMeasurable
    (P.menu.floor⁻¹ * C) (.of_forall fun X => ?_)
  rw [Real.norm_eq_abs]
  exact (L.score_le h y X).trans
    (mul_le_mul_of_nonneg_left (hC y X) (inv_nonneg.mpr P.menu.pos.le))

def score (h : Fixed P i μ n hn Δ K) (y : P.menu.A) : Lp ℝ 2 μ.toMeasure :=
  (L.score_mem h y).toLp (L.scoreFn K y)

theorem score_ae (y : P.menu.A) : L.score h y =ᵐ[μ.toMeasure] L.scoreFn K y :=
  (L.score_mem h y).coeFn_toLp

theorem score_region (y : P.menu.A) :
    L.score h y ∈ lpMeas ℝ ℝ (localField (region P i)) 2 μ.toMeasure :=
  mem_lpMeas_iff_aestronglyMeasurable.mpr
    ((L.score_local h y).aestronglyMeasurable.congr (L.score_ae h y).symm)

end Signed

theorem score_norm (h : Fixed P i μ n hn Δ K) (L : Direction P i) (y : P.menu.A) :
    ‖(signed L).score h y‖ ≤ P.menu.floor⁻¹ * ‖L.vector μ y‖ := by
  rw [← abs_of_pos (inv_pos.mpr P.menu.pos),← Real.norm_eq_abs,← norm_smul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [(signed L).score_ae h y,L.vector_ae μ y,
    Lp.coeFn_smul P.menu.floor⁻¹ (L.vector μ y)] with X h₁ h₂ h₃
  rw [h₁,h₃,Pi.smul_apply,h₂,smul_eq_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,
    abs_of_pos (inv_pos.mpr P.menu.pos)]
  exact (signed L).score_le h y X

end UniqueCFT.Report.Projection
end
