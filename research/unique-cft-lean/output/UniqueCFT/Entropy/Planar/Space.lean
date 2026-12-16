module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Ring

/-! The complex L² of a plane record in its ambient probability space.
Using the measurable subspace retains the common measure for the
various regions and their intersections. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open MeasureTheory Filter
open scoped ComplexConjugate InnerProductSpace

variable {α : Type*} (m : MeasurableSpace α) [m₀ : MeasurableSpace α] (μ : Measure α)

/-- The plane Hilbert space with ambient field measure μ. -/
abbrev Space := ↥(lpMeas ℂ ℂ m 2 μ)

def vacuum [IsFiniteMeasure μ] : Space m μ :=
  ⟨Lp.const 2 μ 1, mem_lpMeas_iff_aestronglyMeasurable.mpr
    (aestronglyMeasurable_const.congr (Lp.coeFn_const 2 μ (1 : ℂ)).symm)⟩

theorem vacuum_ae [IsFiniteMeasure μ] :
    (vacuum m μ).val =ᵐ[μ] (fun _ => (1 : ℂ)) :=
  Lp.coeFn_const 2 μ (1 : ℂ)

theorem norm_vacuum [IsProbabilityMeasure μ] : ‖vacuum m μ‖ = 1 := by
  change ‖Lp.const 2 μ (1 : ℂ)‖ = 1
  simp [Lp.norm_const' (μ := μ) (p := 2) (1 : ℂ) (by norm_num) (by norm_num)]

section Readings

variable [Fact (m ≤ m₀)] (g : α → ℂ)
    (hg : AEStronglyMeasurable[m] g μ) (hb : ∃ K : ℝ, ∀ᵐ ω ∂μ, ‖g ω‖ ≤ K)

theorem reading_mem (x : Space m μ)
    (hg : AEStronglyMeasurable[m] g μ) (hb : ∃ K : ℝ, ∀ᵐ ω ∂μ, ‖g ω‖ ≤ K) :
    MemLp (fun ω => g ω * x.val ω) 2 μ := by
  obtain ⟨K, hK⟩ := hb
  apply (Lp.memLp x.val).of_le_mul (c := K)
  · exact (hg.mul (lpMeas.aestronglyMeasurable x)).mono (Fact.out : m ≤ m₀)
  filter_upwards [hK] with ω h
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

def reading (x : Space m μ) : Space m μ :=
  ⟨(reading_mem m μ g x hg hb).toLp _,
    mem_lpMeas_iff_aestronglyMeasurable.mpr ((hg.mul (lpMeas.aestronglyMeasurable x)).congr
      (MemLp.coeFn_toLp _).symm)⟩

theorem reading_ae (x : Space m μ) :
    (reading m μ g hg hb x).val =ᵐ[μ] fun ω => g ω * x.val ω :=
  MemLp.coeFn_toLp (reading_mem m μ g x hg hb)

/-- Multiplication by an essentially bounded complex record. -/
def mul : Space m μ →L[ℂ] Space m μ := by
  let A : Space m μ →ₗ[ℂ] Space m μ := {
    toFun := reading m μ g hg hb
    map_add' := by
      intro x y
      apply Subtype.ext
      apply Lp.ext
      filter_upwards [reading_ae m μ g hg hb (x + y), reading_ae m μ g hg hb x,
        reading_ae m μ g hg hb y, Lp.coeFn_add x.val y.val,
        Lp.coeFn_add (reading m μ g hg hb x).val (reading m μ g hg hb y).val] with ω h h₁ h₂ h₃ h₄
      exact h.trans ((congrArg (g ω * ·) h₃).trans (by
        simp only [Pi.add_apply, mul_add]
        exact (congrArg₂ (· + ·) h₁ h₂).symm.trans h₄.symm))
    map_smul' := by
      intro z x
      apply Subtype.ext
      apply Lp.ext
      filter_upwards [reading_ae m μ g hg hb (z • x), reading_ae m μ g hg hb x,
        Lp.coeFn_smul z x.val, Lp.coeFn_smul z (reading m μ g hg hb x).val]
        with ω h h₁ h₂ h₃
      refine h.trans ((congrArg (g ω * ·) h₂).trans (Eq.trans ?_ h₃.symm))
      simp only [Pi.smul_apply, smul_eq_mul, h₁, mul_left_comm (g ω)] }
  exact A.mkContinuous hb.choose (fun x => by
    apply Lp.norm_le_mul_norm_of_ae_le_mul (f := (A x).val) (g := x.val)
    filter_upwards [reading_ae m μ g hg hb x, hb.choose_spec] with ω hx h
    exact (congrArg norm hx).trans_le ((norm_mul _ _).trans_le
      (mul_le_mul_of_nonneg_right h (norm_nonneg _))))

theorem mul_ae (x : Space m μ) :
    (mul m μ g hg hb x).val =ᵐ[μ] fun ω => g ω * x.val ω :=
  reading_ae m μ g hg hb x

end Readings
end UniqueCFT.Entropy.Planar
end
