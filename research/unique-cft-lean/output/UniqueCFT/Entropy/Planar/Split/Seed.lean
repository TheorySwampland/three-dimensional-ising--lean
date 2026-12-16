module

public import UniqueCFT.Entropy.Planar.Update

/-! Two successive planar updates acting on a corrected exterior.
The resulting real coefficient is bounded above and bounded strictly
away from zero on the entire probability space, modulo null sets. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open MeasureTheory Filter

variable {α : Type*} {m n n' Z : MeasurableSpace α} [m₀ : MeasurableSpace α]
    {μ : Measure α} {q p r f : α → ℝ}

namespace Correction

/-- Coefficient left by one update acting on an exterior vector
times a prescribed bounded multiplier. -/
def updateWeight (_a : Correction m n μ q) (f : α → ℝ) : α → ℝ :=
  (fun ω => Real.sqrt (q ω)) * μ[(fun ω => Real.sqrt (q ω)) * f | n]

theorem update_record (a : Correction m n μ q) (hf : RecordBound μ m f) :
    RecordBound μ m (a.updateWeight f) :=
  a.root.mul (((a.root.mul hf).cond n).mono a.sub)

theorem root_lower (a : Correction m n μ q) :
    ∃ l : ℝ, 0 < l ∧ ∀ᵐ ω ∂μ, l ≤ Real.sqrt (q ω) := by
  obtain ⟨K, hK, hk⟩ := a.bound
  exact ⟨_, Real.sqrt_pos_of_pos (one_div_pos.mpr hK),
    hk.mono fun _ h => Real.sqrt_le_sqrt h.1⟩

variable [Fact (m ≤ m₀)] [IsFiniteMeasure μ]

theorem update_lower (a : Correction m n μ q) (hf : RecordBound μ m f)
    (hlo : ∃ l : ℝ, 0 < l ∧ ∀ᵐ ω ∂μ, l ≤ f ω) :
    ∃ l : ℝ, 0 < l ∧ ∀ᵐ ω ∂μ, l ≤ a.updateWeight f ω := by
  obtain ⟨u, hu, huq⟩ := a.root_lower
  obtain ⟨v, hv, hvf⟩ := hlo
  have hm : m ≤ m₀ := Fact.out
  have he := condExp_mono (m := n) (integrable_const (u*v))
    ((a.root.mul hf).integrable hm) (by
      filter_upwards [huq,hvf] with ω h₁ h₂
      exact mul_le_mul h₁ h₂ hv.le (Real.sqrt_nonneg _))
  rw [condExp_const (a.sub.trans hm)] at he
  refine ⟨u * (u*v), mul_pos hu (mul_pos hu hv), ?_⟩
  filter_upwards [huq,he] with ω h₁ h₂
  exact mul_le_mul h₁ h₂ (mul_pos hu hv).le (Real.sqrt_nonneg _)

theorem update_apply (a : Correction m n μ q) (hf : RecordBound μ m f)
    {x : Space m μ} (hx : AEStronglyMeasurable[n] x.val μ) :
    a.op (hf.op x) = (a.update_record hf).op x := by
  let g := ((a.root.mul hf).cond n).mono a.sub
  change a.root.op (projection μ a.sub ((a.root.op * hf.op) x)) = _
  rw [a.root.op_mul, RecordBound.project_product _ a.sub hx]
  change (a.root.op * g.op) x = _
  rw [RecordBound.op_mul]
  rfl

end Correction

def seed (a : Correction m n μ q) (b : Correction m n' μ p) (_c : Correction m Z μ r) :
    α → ℝ := a.updateWeight (b.updateWeight (fun ω => Real.sqrt (r ω)))

variable (a : Correction m n μ q) (b : Correction m n' μ p) (c : Correction m Z μ r)

theorem seed_record : RecordBound μ m (seed a b c) :=
  a.update_record (b.update_record c.root)

variable [Fact (m ≤ m₀)] [IsFiniteMeasure μ]

theorem seed_lower : ∃ l : ℝ, 0 < l ∧ ∀ᵐ ω ∂μ, l ≤ seed a b c ω :=
  a.update_lower (b.update_record c.root) (b.update_lower c.root c.root_lower)

variable (hZ : Z ≤ n) (hZ' : Z ≤ n')
include hZ hZ'

theorem seed_apply {x : Space m μ} (hx : AEStronglyMeasurable[Z] x.val μ) :
    (a.op * b.op) (c.root.op x) = (seed_record a b c).op x := by
  rw [mul_apply_eq_comp, b.update_apply c.root (hx.mono hZ'),
    a.update_apply _ (hx.mono hZ)]
  rfl

theorem seed_op :
    a.op * b.op * c.root.op * projection μ c.sub =
      (seed_record a b c).op * projection μ c.sub :=
  ContinuousLinearMap.ext fun x => seed_apply a b c hZ hZ' (projection_adapted μ c.sub x)

end UniqueCFT.Entropy.Planar
end
