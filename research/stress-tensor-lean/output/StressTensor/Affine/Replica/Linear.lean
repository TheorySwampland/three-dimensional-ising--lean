module

public import UniqueCFT.Observation.SignalDyadic

/-! A predictor increment against arbitrary deterministic signed weights.
Fixing the other replica first allows the weights to contain a nonlocal
projection of its signal. Only the unfixed replica is colored. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Replica

open UniqueCFT.Observation.Signal
open scoped Finset

variable {Ω I B C A : Type*} [Fintype Ω] [Fintype I]
    {p : Ω → ℝ} {σ H K : I → Ω → ℝ} {V L x r d M γ : ℝ}

def delta (w : I → ℝ) (H K : I → Ω → ℝ) (s : Finset I) (ω : Ω) : ℝ :=
  ∑ i ∈ s, w i * (H i ω - K i ω)

omit [Fintype I] [Fintype Ω] in
private theorem delta_bound (w : I → ℝ) (hw : ∀ i, |w i| ≤ 2 * d * r)
    (hH : ∀ i ω, |H i ω| ≤ r) (hK : ∀ i ω, |K i ω| ≤ r)
    (s : Finset I) (ω : Ω) :
    |delta w H K s ω| ≤ (#s : ℝ) * (2 * d * (2 * r ^ 2)) := by
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul]
  exact (mul_le_mul (hw i) ((abs_sub _ _).trans (add_le_add (hH i ω) (hK i ω)))
    (abs_nonneg _) ((abs_nonneg _).trans (hw i))).trans_eq (by ring)

omit [Fintype I] in
private theorem delta_centered (w : I → ℝ)
    (s : B → Finset I) (R : B → Ω → A)
    (hH : ∀ b, ∀ i ∈ s b, Predicts p (σ i) (H i) (R b))
    (hK : ∀ b, ∀ i ∈ s b, Predicts p (σ i) (K i) (R b))
    (hsep : ∀ b c, c ≠ b → ∀ ω τ, R b ω = R b τ → ∀ i ∈ s c,
      H i ω = H i τ ∧ K i ω = K i τ) :
    BlockCentered p (fun b => delta w H K (s b)) := by
  intro b G hG
  have hg : ∀ ω τ, R b ω = R b τ → G ω = G τ := by
    intro ω τ e
    refine hG ω τ fun c hc => Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hh, hk⟩ := hsep b c hc ω τ e i hi
    rw [hh, hk]
  unfold delta
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i hi => ?_
  have he := ((hH b i hi) G hg).symm.trans ((hK b i hi) G hg)
  simp only [mul_left_comm (p _ * G _) (w i), ← Finset.mul_sum, mul_sub,
    Finset.sum_sub_distrib, he, sub_self]

variable [Fintype C] [Fintype B]

/-- The projection costs at most a factor two in supremum norm. The
r² scale in the cost contains one factor from each replica. -/
theorem linear_step (step : PredictorStep p σ H K C B A V L x r)
    (hp : ∀ ω, 0 ≤ p ω) (h1 : ∑ ω, p ω = 1)
    (w : I → ℝ) (hw : ∀ i, |w i| ≤ 2 * d * r)
    (hV : (Fintype.card I : ℝ) ≤ V) (hL : 0 ≤ L) (hx : 0 < x) (hd : 0 ≤ d)
    (hM : 0 ≤ M) (hsize : V * d * r ^ 2 ≤ M * x ^ (-(2 * γ))) :
    Subgaussian p (fun ω => ∑ i, w i * (H i ω - K i ω))
      ((Fintype.card C : ℝ) * (4 * L * M * x ^ (3 / 2 - 2 * γ))) := by
  have hs : V * (2 * d) * r ^ 2 ≤ 2 * M * x ^ (-(2 * γ)) := by linarith only [hsize]
  have h := Subgaussian.sum Finset.univ
    (fun c ω => ∑ b, delta w H K (step.coloring.sites c b) ω)
    (fun _ : C => 2 * L * (2 * M) * x ^ (3 / 2 - 2 * γ)) hp h1 (fun c _ =>
      (delta_centered w (step.coloring.sites c) (step.record c) (step.before c)
        (step.after c) (step.separated c)).subgaussian hp h1 _
        (fun b => delta_bound w hw step.bound_before step.bound_after (step.coloring.sites c b))
        (by positivity) (step.coloring.cost_le_scale c hV hL hx (by positivity) (step.size c) hs))
  simpa only [delta, step.coloring.sum_sites, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, show 2 * L * (2 * M) = 4 * L * M by ring] using h

/-- Remove the conditioning when the bound for the other replica is
deterministic. -/
theorem lift_left {F : Ω × Ω → ℝ} {a : ℝ} (hp : ∀ ω, 0 ≤ p ω) (h1 : ∑ ω, p ω = 1)
    (ha : 0 ≤ a) (h : ∀ τ, Subgaussian p (fun ω => F (ω, τ)) a) :
    Subgaussian (pairWeight p) F a := by
  refine ⟨ha, fun t => ?_⟩
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  calc
    _ = ∑ τ, p τ * (∑ ω, p ω * Real.exp (t * F (ω, τ))) := by
      simp only [pairWeight, Finset.mul_sum]
      exact Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun ω _ => by ring
    _ ≤ ∑ τ, p τ * Real.exp (a ^ 2 * t ^ 2 / 2) :=
      Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left ((h τ).bound t) (hp τ)
    _ = _ := by rw [← Finset.sum_mul, h1, one_mul]

theorem lift_right {F : Ω × Ω → ℝ} {a : ℝ} (hp : ∀ ω, 0 ≤ p ω) (h1 : ∑ ω, p ω = 1)
    (ha : 0 ≤ a) (h : ∀ ω, Subgaussian p (fun τ => F (ω, τ)) a) :
    Subgaussian (pairWeight p) F a := by
  refine ⟨ha, fun t => ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [pairWeight, mul_assoc, ← Finset.mul_sum]
  exact (Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left ((h ω).bound t)
    (hp ω))).trans_eq (by rw [← Finset.sum_mul, h1, one_mul])

end StressTensor.Affine.Replica
end
