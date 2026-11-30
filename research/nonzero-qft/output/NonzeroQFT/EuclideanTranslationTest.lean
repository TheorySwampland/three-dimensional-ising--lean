module

public import ConstructiveQFT.OsterwalderSchraderAxiom.ScalarField
import Mathlib.Analysis.Calculus.MeanValue

/-! Simultaneous translations of joint Schwartz tests. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom Filter
open scoped Topology

/-- Translate every insertion point by the same Euclidean displacement. -/
def translateTest {n : ℕ} (u : Point 2) (f : Test 2 n) : Test 2 n :=
  f.compSubConstCLM ℝ (fun _ => -u)

@[simp] theorem translateTest_apply {n : ℕ} (u : Point 2) (f : Test 2 n) (x : Config 2 n) :
    translateTest u f x = f (fun i => x i + u) := by
  simp [translateTest, Pi.sub_def]

private theorem shift_seminorm_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : SchwartzMap E ℂ) (k l : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : E, ‖h‖ ≤ 1 →
      SchwartzMap.seminorm ℝ k l (f.compSubConstCLM ℝ h - f) ≤ C * ‖h‖ := by
  let C := 2 ^ k * (Finset.Iic (k, l + 1)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f
  have hC : 0 ≤ C := mul_nonneg (by positivity) (apply_nonneg _ _)
  refine ⟨C, hC, fun h hh => SchwartzMap.seminorm_le_bound ℝ k l _ (mul_nonneg hC (norm_nonneg _)) ?_⟩
  intro x
  let D := iteratedFDeriv ℝ l (f : E → ℂ)
  have hD : Differentiable ℝ D :=
    (f.smooth (l + 1)).differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self l)
  by_cases hx : ‖x‖ ^ k = 0
  · simpa only [hx, zero_mul] using mul_nonneg hC (norm_nonneg h)
  have hpos : 0 < ‖x‖ ^ k := lt_of_le_of_ne (by positivity) (Ne.symm hx)
  have hder (y : E) (hy : y ∈ Metric.closedBall x 1) : ‖fderiv ℝ D y‖ ≤ C / ‖x‖ ^ k := by
    have hxy : ‖x‖ ≤ 1 + ‖y‖ := by
      have hdist : ‖x - y‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hy
      linarith [norm_sub_norm_le x y]
    apply (le_div_iff₀ hpos).mpr
    rw [mul_comm]
    change ‖x‖ ^ k * ‖fderiv ℝ (iteratedFDeriv ℝ l (f : E → ℂ)) y‖ ≤ C
    rw [norm_fderiv_iteratedFDeriv]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hxy k) (norm_nonneg _)).trans ?_
    exact SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, l + 1)) le_rfl le_rfl f y
  have hin : x - h ∈ Metric.closedBall x 1 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hh
  have hdiff := (convex_closedBall x 1).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hD y) hder (Metric.mem_closedBall_self zero_le_one) hin
  have hsub : iteratedFDeriv ℝ l (f.compSubConstCLM ℝ h - f : SchwartzMap E ℂ) x =
      D (x - h) - D x := by
    change iteratedFDeriv ℝ l ((⇑(f.compSubConstCLM ℝ h)) - ⇑f) x = _
    rw [iteratedFDeriv_sub_apply ((f.compSubConstCLM ℝ h).smooth _).contDiffAt (f.smooth _).contDiffAt]
    exact congrArg (· - D x) (iteratedFDeriv_comp_sub (f := (f : E → ℂ)) l h x)
  rw [hsub]
  grw [hdiff]
  simp only [sub_sub_cancel_left, norm_neg]
  field_simp
  exact le_rfl

/-- Translating a fixed complex Schwartz function is continuous in the translation vector. -/
theorem continuous_schwartz_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : SchwartzMap E ℂ) : Continuous (fun h : E => f.compSubConstCLM ℝ h) := by
  have hzero : Tendsto (fun h : E => f.compSubConstCLM ℝ h) (𝓝 0) (𝓝 f) := by
    rw [(schwartz_withSeminorms ℝ E ℂ).tendsto_nhds]
    rintro ⟨k, l⟩ ε hε
    obtain ⟨C, _, hbound⟩ := shift_seminorm_bound f k l
    have hsmall : ∀ᶠ h : E in 𝓝 0, C * ‖h‖ < ε :=
      (by simpa using (tendsto_norm_zero (E := E)).const_mul C :
        Tendsto (fun h : E => C * ‖h‖) (𝓝 0) (𝓝 0)).eventually
        (isOpen_Iio.mem_nhds hε)
    filter_upwards [Metric.closedBall_mem_nhds (0 : E) one_pos, hsmall] with h hh hsmall
    rw [Metric.mem_closedBall, dist_zero_right] at hh
    exact (hbound h hh).trans_lt hsmall
  rw [continuous_iff_continuousAt]
  intro h
  have hsub : Tendsto (fun u : E => u - h) (𝓝 h) (𝓝 0) :=
    (continuous_id.sub continuous_const).tendsto' h 0 (sub_self h)
  have hshift : Tendsto (SchwartzMap.compSubConstCLM ℝ h) (𝓝 f)
      (𝓝 (f.compSubConstCLM ℝ h)) := (SchwartzMap.compSubConstCLM ℝ h).continuous.tendsto f
  simpa only [ContinuousAt, Function.comp_def, SchwartzMap.compSubConstCLM_comp, sub_add_cancel]
    using hshift.comp (hzero.comp hsub)

/-- Translating every insertion point continuously changes the joint test in the
full Schwartz topology, including its weighted derivative seminorms. -/
theorem continuous_translateTest {n : ℕ} (f : Test 2 n) :
    Continuous (fun u : Point 2 => translateTest u f) :=
  (continuous_schwartz_shift f).comp (continuous_pi fun _ => continuous_neg)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
