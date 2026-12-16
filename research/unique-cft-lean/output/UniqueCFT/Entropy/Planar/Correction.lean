module

public import UniqueCFT.Entropy.Planar.Multiplier
import Mathlib.Tactic.Positivity

/-! A bounded density correction on the plane. Its square root
identifies all exterior vectors with the reference-law range. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open MeasureTheory Filter

variable {α : Type*} {m n : MeasurableSpace α} [m₀ : MeasurableSpace α] {μ : Measure α}
    {q f : α → ℝ}

variable (m n μ) in
/-- q is the reciprocal likelihood of the true conditional law relative
to the local reference law. Its exterior conditional mean equals one. -/
structure Correction (q : α → ℝ) : Prop where
  sub : n ≤ m
  measurable : AEStronglyMeasurable[m] q μ
  bound : ∃ K : ℝ, 0 < K ∧ ∀ᵐ ω ∂μ, 1 / K ≤ q ω ∧ q ω ≤ K
  normalized : μ[q | n] =ᵐ[μ] fun _ => (1 : ℝ)

variable [Fact (m ≤ m₀)]

theorem RecordBound.op_congr {g : α → ℝ} (hf : RecordBound μ m f) (hg : RecordBound μ m g)
    (he : f =ᵐ[μ] g) : hf.op = hg.op := by
  apply operator_ext
  intro x
  exact (hf.op_smul x).trans ((he.smul EventuallyEq.rfl).trans (hg.op_smul x).symm)

theorem RecordBound.project_product [IsFiniteMeasure μ]
    (hf : RecordBound μ m f) (hn : n ≤ m)
    {x : Space m μ} (hx : AEStronglyMeasurable[n] x.val μ) :
    projection μ hn (hf.op x) = ((hf.cond n).mono hn).op x := by
  have hi := (Lp.memLp (hf.op x).val).integrable (by norm_num)
  refine eq_of_ae (((projection_ae μ hn _).trans (condExp_congr_ae (hf.op_smul x))).trans ?_)
  exact (condExp_smul_of_aestronglyMeasurable_right (hf.integrable Fact.out)
    (hi.congr (hf.op_smul x)) hx).trans (((hf.cond n).mono hn).op_smul x).symm

namespace Correction

variable (h : Correction m n μ q)

include h

omit [Fact (m ≤ m₀)] in
theorem record : RecordBound μ m q :=
  .of_bounds h.measurable h.bound

omit [Fact (m ≤ m₀)] in
theorem positive : ∀ᵐ ω ∂μ, 0 < q ω := by
  obtain ⟨K,hK,hb⟩ := h.bound
  exact hb.mono fun _ hx => (one_div_pos.mpr hK).trans_le hx.1

omit [Fact (m ≤ m₀)] in
theorem root : RecordBound μ m (fun ω => Real.sqrt (q ω)) := by
  obtain ⟨K,hK,hb⟩ := h.bound
  refine ⟨Real.continuous_sqrt.comp_aestronglyMeasurable h.measurable, Real.sqrt K, ?_⟩
  filter_upwards [hb] with ω hx
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt hx.2

omit [Fact (m ≤ m₀)] in
theorem inverse : RecordBound μ m (fun ω => (Real.sqrt (q ω))⁻¹) := by
  obtain ⟨K,hK,hb⟩ := h.bound
  refine ⟨h.root.measurable.inv₀, (Real.sqrt (1 / K))⁻¹, ?_⟩
  filter_upwards [hb] with ω hx
  rw [abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt (q ω))⁻¹)]
  rw [← one_div, ← one_div]
  exact one_div_le_one_div_of_le (Real.sqrt_pos_of_pos (by positivity)) (Real.sqrt_le_sqrt hx.1)

theorem root_square : h.root.op * h.root.op = h.record.op := by
  rw [RecordBound.op_mul]
  apply RecordBound.op_congr
  filter_upwards [h.positive] with ω hx
  exact Real.mul_self_sqrt hx.le

theorem root_inverse : h.root.op * h.inverse.op = 1 := by
  rw [RecordBound.op_mul]
  have h₁ : RecordBound μ m (fun _ => 1) :=
    ⟨aestronglyMeasurable_const, 1, Eventually.of_forall fun _ => abs_one.le⟩
  refine (RecordBound.op_congr _ h₁ ?_).trans (RecordBound.op_one h₁)
  filter_upwards [h.positive] with ω hx
  exact mul_inv_cancel₀ (Real.sqrt_pos_of_pos hx).ne'

theorem inverse_root : h.inverse.op * h.root.op = 1 :=
  (h.inverse.op_commute h.root).eq.trans h.root_inverse

theorem project_root_square [IsFiniteMeasure μ] {x : Space m μ}
    (hx : AEStronglyMeasurable[n] x.val μ) :
    projection μ h.sub (h.root.op (h.root.op x)) = x := by
  have h₁ : RecordBound μ m (fun _ => 1) :=
    ⟨aestronglyMeasurable_const, 1, Eventually.of_forall fun _ => abs_one.le⟩
  change projection μ h.sub ((h.root.op * h.root.op) x) = _
  rw [h.root_square, h.record.project_product h.sub hx,
    RecordBound.op_congr _ h₁ h.normalized, RecordBound.op_one]
  rfl

end Correction
end UniqueCFT.Entropy.Planar
end
