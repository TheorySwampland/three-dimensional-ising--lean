module

public import StressTensor.IsingIII.EvenPair.Basic

/-! # Passing moment bounds through separate real L² limits

At each step the other factors stay fixed. Their product is in L² by
the finite even moments, so the tested moment is a continuous functional
of the remaining factor. No uniform high-moment bound is needed. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Point

open MeasureTheory Filter
open scoped InnerProductSpace Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}

/-- Every nonnegative integral power is square integrable. -/
def Powers (ρ : Measure Ω) (f : Ω → ℝ) : Prop :=
  ∀ n : ℕ, MemLp (fun ω => f ω ^ n) 2 ρ

theorem Powers.mul {f g : Ω → ℝ} (hf : Powers ρ f) (hg : Powers ρ g) :
    Powers ρ (fun ω => f ω * g ω) := by
  intro n
  simp only [mul_pow]
  refine (memLp_two_iff_integrable_sq
    ((hf n).aestronglyMeasurable.mul (hg n).aestronglyMeasurable)).mpr ?_
  change Integrable (fun ω => (f ω ^ n * g ω ^ n) ^ 2) ρ
  simp only [mul_pow, ← pow_mul]
  exact (hf (n * 2)).integrable_mul (hg (n * 2))

variable [IsFiniteMeasure ρ]

theorem powers_prod (s : Finset ι) (g : ι → Ω → ℝ)
    (hg : ∀ i, Powers ρ (g i)) : Powers ρ (fun ω => ∏ j ∈ s, g j ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro n
    simpa only [Finset.prod_empty, one_pow] using (memLp_const (μ := ρ) (p := 2) (1 : ℝ))
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hg i).mul ih

variable [Fintype ι] [DecidableEq ι]

private theorem continuous_factor (g : ι → Lp ℝ 2 ρ) (hg : ∀ i, Powers ρ (g i)) (i : ι) :
    Continuous (fun v : Lp ℝ 2 ρ =>
      ∫ ω, ∏ j, Function.update g i v j ω ∂ρ) := by
  let r (ω : Ω) := ∏ j ∈ Finset.univ.erase i, g j ω
  have hr : MemLp r 2 ρ := by
    simpa only [pow_one, r] using
      (powers_prod (Finset.univ.erase i) (fun j => ⇑(g j)) hg 1)
  have he (v : Lp ℝ 2 ρ) :
      (∫ ω, ∏ j, Function.update g i v j ω ∂ρ) = ⟪v, hr.toLp r⟫_ℝ := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hr.coeFn_toLp] with ω hω
    rw [Real.inner_apply, hω, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      Function.update_self]
    refine congrArg (v ω * ·) (Finset.prod_congr rfl fun j hj => ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp_rw [he]
  exact continuous_id.inner (𝕜 := ℝ) continuous_const

/-- An estimate for all independent choices from sets of approximants
also holds for their respective L² limits. -/
theorem integral_prod_limit {x : ι → Lp ℝ 2 ρ} {u : ι → ℕ → Lp ℝ 2 ρ}
    (hx : ∀ i, Powers ρ (x i)) (hu : ∀ i n, Powers ρ (u i n))
    (ht : ∀ i, Tendsto (u i) atTop (𝓝 (x i)))
    {A : ι → Set ℕ} (hA : ∀ i, ∀ᶠ n in atTop, n ∈ A i)
    {B : Set ℝ} (hB : IsClosed B)
    (hb : ∀ m : ι → ℕ, (∀ i, m i ∈ A i) → (∫ ω, ∏ i, u i (m i) ω ∂ρ) ∈ B) :
    (∫ ω, ∏ i, x i ω ∂ρ) ∈ B := by
  have step (S : Finset ι) (g : ι → Lp ℝ 2 ρ)
      (hg : ∀ i, Powers ρ (g i)) (hs : ∀ i ∈ S, g i = x i)
      (ha : ∀ i ∉ S, ∃ n ∈ A i, g i = u i n) :
      (∫ ω, ∏ i, g i ω ∂ρ) ∈ B := by
    induction S using Finset.induction_on generalizing g with
    | empty =>
      choose m hm he using fun i => ha i (Finset.notMem_empty i)
      rw [show g = fun i => u i (m i) from funext he]
      exact hb m hm
    | @insert i S hi ih =>
      have hh := ((continuous_factor g hg i).tendsto (x i)).comp (ht i)
      rw [← hs i (Finset.mem_insert_self _ _), Function.update_eq_self] at hh
      apply hB.mem_of_tendsto hh
      filter_upwards [hA i] with n hn
      apply ih (Function.update g i (u i n))
      · intro j
        by_cases h : j = i
        · subst j
          rw [Function.update_self]
          exact hu i n
        rw [Function.update_of_ne h]
        exact hg j
      · intro j hj
        have h : j ≠ i := by rintro rfl; exact hi hj
        rw [Function.update_of_ne h]
        exact hs j (Finset.mem_insert_of_mem hj)
      · intro j hj
        by_cases h : j = i
        · subst j
          exact ⟨n,hn,Function.update_self _ _ _⟩
        rw [Function.update_of_ne h]
        exact ha j (by simp [h,hj])
  exact step Finset.univ x hx (fun _ _ => rfl)
    (fun i hi => False.elim (hi (Finset.mem_univ i)))

end StressTensor.IsingIII.EvenPair.Point
end
