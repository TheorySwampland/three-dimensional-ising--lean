module

public import UniqueCFT.Conformal.Domain.PlaneTruncate
public import UniqueCFT.Conformal.Domain.Conditional

/-! Conditional second moments control arbitrary receiving vectors.
Using a finite sum of L² products preserves the area power from the
individual spatial cells. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Plane.JointBound

open MeasureTheory Filter
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Lp ℝ 2 μ} {y : Lp ℂ 2 μ} {B C : ℝ}

theorem mono (h : JointBound f y B) (hbc : B ≤ C) : JointBound f y C := by
  obtain ⟨z, hz, hb⟩ := h
  exact ⟨z, hz, hb.trans hbc⟩

theorem zero (y : Lp ℂ 2 μ) : JointBound 0 y 0 := by
  refine ⟨0, ?_, (norm_zero).le⟩
  filter_upwards [Lp.coeFn_zero ℂ 2 μ, Lp.coeFn_zero ℝ 2 μ] with ω h₁ h₂
  change ((0 : Lp ℂ 2 μ) : Ω → ℂ) ω = ((0 : Lp ℝ 2 μ) : Ω → ℝ) ω • y ω
  simp only [h₁, h₂, Pi.zero_apply, zero_smul]

theorem add (hf : JointBound f y B) (hg : JointBound g y C) : JointBound (f+g) y (B+C) := by
  obtain ⟨p,hp,hb⟩ := hf
  obtain ⟨q,hq,hc⟩ := hg
  refine ⟨p+q, ?_, (norm_add_le p q).trans (add_le_add hb hc)⟩
  filter_upwards [hp,hq,Lp.coeFn_add f g,Lp.coeFn_add p q] with ω hp' hq' he he'
  change (p+q : Lp ℂ 2 μ) ω = (f+g : Lp ℝ 2 μ) ω • y ω
  rw [he', he, Pi.add_apply, Pi.add_apply, hp', hq', add_smul]
  rfl

theorem sum {ι : Type*} (I : Finset ι) (f : ι → Lp ℝ 2 μ) (b : ι → ℝ)
    (h : ∀ i ∈ I, JointBound (f i) y (b i)) :
    JointBound (∑ i ∈ I, f i) y (∑ i ∈ I, b i) := by
  classical
  induction I using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using zero y
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj =>
      h j (Finset.mem_insert_of_mem hj))

theorem of_conditional (hb : 0 ≤ B)
    (h : ConditionalSecond μ (y : Ω → ℂ) (f : Ω → ℝ) B) : JointBound f y (B * ‖y‖) := by
  have hy := Lp.stronglyMeasurable y
  have hf := Lp.stronglyMeasurable f
  obtain ⟨hi,he⟩ := h.weighted hy.measurable hf.measurable
    (g := fun z => ‖z‖^2) (by fun_prop) (fun _ => sq_nonneg _)
    ((Lp.memLp y).integrable_norm_pow (p := 2) (by decide))
  let u (ω : Ω) := f ω • y ω
  have hu (ω : Ω) : ‖u ω‖^2 = f ω ^ 2 * ‖y ω‖^2 := by
    rw [show u ω = f ω • y ω from rfl, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hm : MemLp u 2 μ := (memLp_two_iff_integrable_sq_norm
    (hf.smul hy).aestronglyMeasurable).mpr (hi.congr (Eventually.of_forall fun ω => (hu ω).symm))
  refine ⟨hm.toLp _, MemLp.coeFn_toLp hm, ?_⟩
  apply le_of_sq_le_sq _ (mul_nonneg hb (norm_nonneg _))
  rw [norm_sq, mul_pow, norm_sq]
  refine le_trans (le_of_eq ?_) he
  exact integral_congr_ae ((MemLp.coeFn_toLp hm).mono fun ω hω =>
    (congrArg (fun v => ‖v‖^2) hω).trans (hu ω))

end UniqueCFT.Diamond.Domain.Magnetic.Plane.JointBound
end
