module

public import UniqueCFT.Conformal.Probe.Weight
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Square integrals of the individual endpoint kernels from local
signed overlaps. The endpoint estimate has no velocity factor and is
used only for the contribution from changing the magnetic weights. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe

open MeasureTheory Observation.Collision Overlap

variable {B Ω X : Type*} [MeasurableSpace B] [MeasurableSpace X]
  [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {ρ : Measure B} [IsProbabilityMeasure ρ] {μ ν : Measure X}
  [SigmaFinite μ] [SigmaFinite ν] {p : B → Ω → ℝ} {ξ : Ω → X → ℝ}
  {g : X → ℝ → X} {t γ c K l J : ℝ} {n : ℕ}

/-- Square-integrability on the simultaneous exterior and position law
is computed before applying a change of variables. -/
theorem kernel_memLp (mp : ∀ i, Measurable fun b => p b i)
    (hp : ∀ b i, 0 ≤ p b i) (hp1 : ∀ b, ∑ i, p b i = 1)
    (mξ : ∀ i, Measurable (ξ i)) (hw : Window ρ p ξ γ c K ν l) (n : ℕ) :
    MemLp (fun z => kernel p ξ n z.1 z.2) 2 (ρ.prod (locations ν n)) := by
  have hm : Measurable (fun z : B × (Fin n → X) => kernel p ξ n z.1 z.2) := by
    unfold kernel weightedMoment
    fun_prop
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  exact integrable_weightedMoment_sq (ρ := ρ) (κ := fun _ : Fin n => ν)
    (A := fun _ _ => 1) (a := 1) mp hp hp1 (fun _ => measurable_const)
    (fun _ _ => le_of_eq abs_one) mξ (fun _ => hw.integrable)

private theorem raw_cost (hl : 0 < l) (n : ℕ) (J C a : ℝ) :
    J ^ n * (C ^ n * Real.sqrt (n.factorial : ℝ) * l ^ (a * n)) ^ 2 =
      (J * (C * l ^ a) ^ 2) ^ n * n.factorial := by
  rw [Real.rpow_mul_natCast hl.le, mul_pow J, pow_right_comm _ 2 n, mul_pow C]
  simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg (n.factorial : ℕ))]
  ring

/-- A single geometric cost for every label. -/
theorem endpoint_bound (mp : ∀ i, Measurable fun b => p b i)
    (hp : ∀ b i, 0 ≤ p b i) (hp1 : ∀ b, ∑ i, p b i = 1)
    (mξ : ∀ i, Measurable (ξ i)) (hc : 0 < c) (hK : 1 ≤ K)
    (hw : Window ρ p ξ γ c K ν l)
    (hg : Pullback (locations μ n) (locations ν n) (fun x => positions g x t) (J ^ n)) :
    let F := fun z : B × (Fin n → X) => kernel p ξ n z.1 (positions g z.2 t)
    MemLp F 2 (ρ.prod (locations μ n)) ∧ (∫ z, F z ^ 2 ∂ρ.prod (locations μ n)) ≤
      (J * (labelConstant K c * l ^ kappa γ) ^ 2) ^ n * n.factorial := by
  have hk := kernel_memLp mp hp hp1 mξ hw n
  obtain ⟨ht, hb⟩ := (hg.prod_left ρ).square hk
  refine ⟨ht, hb.trans ?_⟩
  rw [← raw_cost hw.pos]
  apply mul_le_mul_of_nonneg_left _ hg.nonneg
  rw [integral_prod _ hk.integrable_sq]
  have h := moment_bound mp hp hp1 hc hK hw n
  have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)] at hs
  exact hs

end UniqueCFT.Probe
end
