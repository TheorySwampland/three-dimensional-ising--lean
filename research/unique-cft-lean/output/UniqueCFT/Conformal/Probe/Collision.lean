module

public import UniqueCFT.Conformal.Probe.Pair
public import UniqueCFT.Observation.Overlap.Tail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Uniform removal of all pair collisions at a fixed moment order.
The tilt and the external record remain arbitrary throughout. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe

open MeasureTheory MeasureTheory.Measure Metric Set Filter Observation.Collision

/-- Cost on the union of all collision tubes. -/
def collisionCost (n : ℕ) (R K c γ r : ℝ) : ℝ :=
  (n : ℝ) ^ 2 * ((R+1) ^ 3 *
    (labelConstant K c ^ n * Real.sqrt (n.factorial : ℝ)) ^ 2 * r ^ (3 - 4 * γ))

variable {X B Ω : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
  [MeasurableSpace B] [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {ρ : Measure B} [IsProbabilityMeasure ρ] {μ : Measure X} [IsFiniteMeasure μ]
  {p : B → Ω → ℝ} {ξ : Ω → X → ℝ} {γ l r c K R : ℝ}

theorem collision_bound (ν : Measure X) [IsAddHaarMeasure ν]
    (hdim : Module.finrank ℝ X = 3)
    (mp : ∀ s, Measurable fun b => p b s)
    (hp : ∀ b s, 0 ≤ p b s) (hp1 : ∀ b, ∑ s, p b s = 1) (mξ : ∀ s, Measurable (ξ s))
    (hc : 0 < c) (hK : 1 ≤ K) (hl : l ≤ 1) (hγ : γ < 3 / 4)
    (hfull : Window ρ p ξ γ c K μ l)
    (hr : 0 < r) (hr' : r ≤ 1) (hR : 0 ≤ R) (hs : ∀ᵐ x ∂μ, ‖x‖ ≤ R)
    (hball : ∀ x : X, Window ρ p ξ γ c K (μ.restrict (ball x (2*r))) r) (n : ℕ) :
    (∫ z in univ ×ˢ {x : Fin n → X | ¬Separated r x}, kernel p ξ n z.1 z.2 ^ 2
      ∂ρ.prod (locations μ n)) ≤ collisionCost n R K c γ r := by
  let S (k : Fin n × Fin n) := (univ : Set B) ×ˢ
    {x : Fin n → X | k.1 ≠ k.2 ∧ dist (x k.1) (x k.2) < r}
  have ms (k) : MeasurableSet (S k) := MeasurableSet.univ.prod
    ((MeasurableSet.const (k.1 ≠ k.2)).inter (measurableSet_lt
      ((measurable_pi_apply k.1).dist (measurable_pi_apply k.2)) measurable_const))
  have hi := (kernel_memLp mp hp hp1 mξ hfull n).integrable_sq
  have hsub : (univ : Set B) ×ˢ {x : Fin n → X | ¬Separated r x} ⊆ ⋃ k, S k := by
    rintro ⟨b,x⟩ hx
    have h : ¬Separated r x := hx.2
    unfold Separated at h
    push Not at h
    obtain ⟨i,j,hij,hd⟩ := h
    exact mem_iUnion.mpr ⟨(i,j), mem_univ _, hij.symm, hd⟩
  have hle := Overlap.integral_union_le_sum hi (fun _ => sq_nonneg _) S ms
  refine (setIntegral_mono_set hi.integrableOn (ae_of_all _ fun _ => sq_nonneg _)
    (ae_of_all _ fun _ hz => hsub hz)).trans (hle.trans ?_)
  rw [collisionCost, show (n : ℝ) ^ 2 = (Fintype.card (Fin n × Fin n) : ℝ) by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, sq]]
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum ?_
  · rintro ⟨i,j⟩ _
    by_cases hij : i = j
    · subst j
      simp [S]
      positivity
    · simpa only [S, hij, ne_eq, not_false_eq_true, true_and] using
        close_pair ν hdim mp hp hp1 mξ hc hK hl hγ hfull hr hr' hR hs hball hij

open scoped Topology in
theorem tendsto_collisionCost (hγ : γ < 3 / 4) (n : ℕ) (R K c : ℝ) :
    Tendsto (collisionCost n R K c γ) (𝓝 0) (𝓝 0) := by
  have hp : 0 < 3 - 4 * γ := by linarith
  have ht := (Real.continuousAt_rpow_const 0 _ (.inr hp.le)).tendsto
  unfold collisionCost
  simpa only [Real.zero_rpow hp.ne', mul_zero] using
    (ht.const_mul ((R+1)^3 * (labelConstant K c ^ n * Real.sqrt (n.factorial : ℝ)) ^ 2)).const_mul
      ((n : ℝ)^2)

end UniqueCFT.Probe
end
