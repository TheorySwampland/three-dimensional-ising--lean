module

public import UniqueCFT.Entropy.Kosaki.GermEvent
public import UniqueCFT.Entropy.Transfer.Vanish
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The bounded functions of a finite observation which are orthogonal
to a growing binary prefix vanish against every strongly moving bulk
test. The grid index and the prefix length can tend to infinity at
independent rates, with repetitions allowed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Set Filter MeasureTheory Submodule
open scoped Topology RealInnerProductSpace

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {P : Submodule ℝ E} [P.HasOrthogonalProjection]

theorem GermLimit.comp {J : E →ₗᵢ[ℝ] H} {Q : ℕ → Submodule ℝ H}
    [∀ n, (Q n).HasOrthogonalProjection] (h : GermLimit J P Q)
    {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) :
    GermLimit J P (fun n => Q (r n)) := by
  intro u x hu
  refine projection_tendsto_of_dense dense_univ ?_ hu
  intro y _
  exact (h (u := fun _ => J y) (x := y) tendsto_const_nhds).comp hr

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem tendsto_L2_of_bound [IsFiniteMeasure μ] {u : ℕ → Lp ℝ 2 μ} {v : Lp ℝ 2 μ}
    {K : ℝ} (hb : ∀ n, ∀ᵐ ω ∂μ, |u n ω| ≤ K)
    (ht : ∀ᵐ ω ∂μ, Tendsto (fun n => u n ω) atTop (𝓝 (v ω))) :
    Tendsto u atTop (𝓝 v) := by
  have hv : ∀ᵐ ω ∂μ, |v ω| ≤ K := by
    filter_upwards [ht, ae_all_iff.mpr hb] with ω h h'
    exact le_of_tendsto' h.abs h'
  have hd := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n ω => (u n ω - v ω) ^ 2) (f := fun _ => (0 : ℝ)) (fun _ => (K + K) ^ 2)
    (fun n => ((Lp.aestronglyMeasurable (u n)).sub (Lp.aestronglyMeasurable v)).pow 2)
    (integrable_const _)
  have ha (n : ℕ) : ∀ᵐ ω ∂μ, ‖(u n ω - v ω) ^ 2‖ ≤ (K + K) ^ 2 := by
    filter_upwards [hb n, hv] with ω hw hw'
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.mpr ((abs_sub _ _).trans ((add_le_add hw hw').trans (le_abs_self _)))
  have hc : ∀ᵐ ω ∂μ, Tendsto (fun n => (u n ω - v ω) ^ 2) atTop (𝓝 0) := by
    filter_upwards [ht] with ω hω
    simpa only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (hω.sub_const (v ω)).pow 2
  have hs : Tendsto (fun n => ‖u n - v‖ ^ 2) atTop (𝓝 0) := by
    rw [integral_zero] at hd
    refine (hd ha hc).congr fun n => ?_
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (u n) v] with ω hω
    rw [hω, Pi.sub_apply, Real.inner_apply, sq]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.sqrt

variable {A : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, MeasurableSpace (A n)]
    [∀ n, MeasurableSingletonClass (A n)] {z : ∀ n, Ω → A n} [IsProbabilityMeasure μ]
    {p : ∀ n, A n → ℝ} {label : ∀ n, ℕ → A n → Bool}
    {J : E →ₗᵢ[ℝ] Lp ℝ 2 μ} {r m : ℕ → ℕ}

def prefixLabel (label : ∀ n, ℕ → A n → Bool) (m n : ℕ) (a : A n) (i : Fin m) : Bool :=
  label n i a

theorem GermLimit.invisible_prefix {hz : ∀ n, Measurable (z n)}
    (h : GermLimit J P (fun n => recordSpace μ (hz n)))
    (hlaw : ∀ n (F : A n → ℝ), (∫ ω, F (z n ω) ∂μ) = ∑ a, p n a * F a)
    {b : ℕ → E} (hd : P ≤ (Submodule.span ℝ (range b)).topologicalClosure)
    {event : ℕ → Ω → Bool}
    (he : ∀ i, J (b i) =ᵐ[μ] fun ω => if event i ω then (1 : ℝ) else 0)
    (hs : ∀ᵐ ω ∂μ, ∀ l : ℕ, ∀ᶠ n in atTop,
      prefixLabel label l n (z n ω) = fun i : Fin l => event i ω)
    (hr : Tendsto r atTop atTop) (hm : Tendsto m atTop atTop)
    {f : ∀ n, A (r n) → ℝ}
    (hf : ∀ n, Transfer.Invisible p (prefixLabel label) (r n) (m n) (f n))
    {u : ℕ → Lp ℝ 2 μ} {x : E} (hu : Tendsto u atTop (𝓝 (J x))) :
    Tendsto (fun n => ∫ ω, f n (z (r n) ω) * u n ω ∂μ) atTop (𝓝 0) := by
  let F (n : ℕ) := recordMap μ (hz (r n)) (f n)
  have hb (n : ℕ) : ‖F n‖ ≤ 1 := by
    have ha : ∀ᵐ ω ∂μ, ‖F n ω‖ ≤ 1 := by
      filter_upwards [recordMap_ae μ (hz (r n)) (f n)] with ω hω
      rw [show F n ω = _ from hω, Real.norm_eq_abs]
      exact (hf n).1 _
    simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound zero_le_one ha
  have hi (n : ℕ) : F n ∈ recordSpace μ (hz (r n)) := ⟨f n, rfl⟩
  refine (GermLimit.invisible (h.comp hr) hb hi hd ?_ hu).congr fun n => ?_
  case refine_2 =>
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [recordMap_ae μ (hz (r n)) (f n)] with ω hω
    rw [show F n ω = _ from hω, Real.inner_apply]
  rintro _ ⟨i, rfl⟩
  let g (n : ℕ) (a : A (r n)) := if label (r n) i a then (1 : ℝ) else 0
  let v (n : ℕ) := recordMap μ (hz (r n)) (g n)
  have hv (n : ℕ) : v n =ᵐ[μ] fun ω => g n (z (r n) ω) := recordMap_ae μ _ _
  refine ⟨v, tendsto_L2_of_bound (K := 1) ?_ ?_, tendsto_const_nhds.congr' ?_⟩
  · intro n
    filter_upwards [hv n] with ω hω
    rw [hω]
    unfold g
    split <;> simp
  · filter_upwards [ae_all_iff.mpr hv, he i, hs] with ω h₁ h₂ h₃
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hr.eventually (h₃ (i + 1))] with n hn
    have ha : label (r n) i (z (r n) ω) = event i ω :=
      congrFun hn ⟨i, Nat.lt_succ_self i⟩
    simp only [h₁ n, h₂, g, ha]
  · filter_upwards [hm.eventually (eventually_gt_atTop i)] with n hn
    have ht := (hf n).2 (fun a => if a ⟨i, hn⟩ then (1 : ℝ) else 0)
    have h0 : (∫ ω, f n (z (r n) ω) * g n (z (r n) ω) ∂μ) = 0 := by
      rw [hlaw (r n) (fun a => f n a * g n a)]
      simp only [← mul_assoc]
      exact ht
    rw [← h0, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [recordMap_ae μ (hz (r n)) (f n), hv n] with ω h₁ h₂
    rw [show F n ω = _ from h₁, h₂, Real.inner_apply]

end UniqueCFT.Entropy.Kosaki
end
