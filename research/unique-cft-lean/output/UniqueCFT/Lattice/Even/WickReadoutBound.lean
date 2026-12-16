module

public import UniqueCFT.Lattice.Even.WickReadout
public import UniqueCFT.Lattice.Even.WickLimit

/-! Uniform moments for products of smeared fields with independently
chosen samplers and bounded weights. A single even moment per factor
controls every subproduct used in the telescoping of a mixed moment. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Sampling

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {R : ℝ}

theorem readout_even_bound (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hK : RepresentsSeparatedMoments μ K) (hR : 0 < R) (k : ℕ) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ (P : Grid (mesh n)) (f : Point 2 → ℝ),
      Measurable f → (∀ x, |f x| ≤ B) →
      (∫ σ, (readout ν p P R f σ ^ 2) ^ k ∂ν.val.toMeasure) ≤ C := by
  obtain ⟨g, hg, hb⟩ := spinMomentDensity_majorant hμ hK hR (k * 2)
  let V := configurationVolume R (k * 2)
  let H := fun x => |B| ^ (k * 2) * |g x|
  have hi : Integrable H V := (hg.integrable (by norm_num)).abs.const_mul _
  refine ⟨∫ x, H x ∂V, integral_nonneg (fun x => by unfold H; positivity), ?_⟩
  filter_upwards [hb] with n hn
  intro P f hm hf
  have he := integral_readout_prod ν p (fun _ : Fin (k * 2) => P) R (fun _ => f)
    (fun _ => hm) (fun _ => hf)
  simp only [Fin.prod_const] at he
  have hp (r : ℝ) : r ^ (k * 2) = (r ^ 2) ^ k := by rw [Nat.mul_comm k 2, pow_mul]
  simp_rw [hp] at he
  rw [he]
  apply integral_mono_ae (integrable_readout_density ν p (fun _ => P) R (fun _ => f)
    (fun _ => hm) (fun _ => hf)) hi
  filter_upwards [ae_configuration R (k * 2)] with x hx
  refine (le_abs_self _).trans ?_
  rw [abs_mul, Finset.abs_prod]
  have hw : (∏ i, |f (x i)|) ≤ |B| ^ (k * 2) := by
    rw [← Fin.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      (fun _ _ => (hf _).trans (le_abs_self _))
  exact mul_le_mul hw ((hn P x hx.1 hx.2).trans (le_abs_self _))
    (abs_nonneg _) (by positivity)

private theorem subproduct_sq_le {k : ℕ} (f : Fin k → ℝ) (s : Finset (Fin k)) :
    (∏ i ∈ s, f i) ^ 2 ≤ 1 + ∑ i, (f i ^ 2) ^ k := by
  have hs : 0 ≤ ∑ i, (f i ^ 2) ^ k := Finset.sum_nonneg fun _ _ => by positivity
  rcases s.eq_empty_or_nonempty with he | he
  · simp [he, hs]
  obtain ⟨j, _, hj⟩ := s.exists_max_image (fun i => f i ^ 2) he
  have hc : s.card ≤ k := by simpa using Finset.card_le_univ s
  rw [← Finset.prod_pow]
  calc
    _ ≤ ∏ _ ∈ s, max 1 (f j ^ 2) := Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _)
      (fun i hi => (hj i hi).trans (le_max_right _ _))
    _ = max 1 (f j ^ 2) ^ s.card := Finset.prod_const _
    _ ≤ max 1 (f j ^ 2) ^ k := pow_le_pow_right₀ (le_max_left _ _) hc
    _ ≤ _ := by
      rw [max_pow_of_nonneg zero_le_one (sq_nonneg _) k, one_pow]
      exact max_le (le_add_of_nonneg_right hs) ((Finset.single_le_sum
        (f := fun i => (f i ^ 2) ^ k) (fun _ _ => by positivity) (Finset.mem_univ j)).trans
          (le_add_of_nonneg_left zero_le_one))

/-- A common squared bound for all subproducts. Both the test weights
and the sampling rules may change independently with the mesh. -/
theorem readout_prod_sq_bound (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hK : RepresentsSeparatedMoments μ K) (hR : 0 < R) (k : ℕ) (B₀ : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ (P : Fin k → Grid (mesh n)) (f : Fin k → Point 2 → ℝ),
      (∀ i, Measurable (f i)) → (∀ i x, |f i x| ≤ B₀) → ∀ s : Finset (Fin k),
      (∫ σ, (∏ i ∈ s, readout ν p (P i) R (f i) σ) ^ 2 ∂ν.val.toMeasure) ≤ B := by
  obtain ⟨C, hc, hb⟩ := readout_even_bound hμ hK hR k B₀
  refine ⟨1 + k * C, by positivity, ?_⟩
  filter_upwards [hb] with n hn
  intro P f hm hf s
  let H := fun (i : Fin k) (σ : SpinConfiguration) => (readout ν p (P i) R (f i) σ ^ 2) ^ k
  have hi (i : Fin k) : Integrable (H i) ν.val.toMeasure := by
    simpa only [Fin.prod_const, pow_mul, H] using
      integrable_readout_prod ν p (fun _ : Fin (2 * k) => P i) R (fun _ => f i)
        (fun _ => hm i) (fun _ => hf i)
  have ht := integrable_finsetSum Finset.univ (fun i _ => hi i)
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    ((integrable_const (1 : ℝ)).add ht) (Eventually.of_forall fun σ =>
      subproduct_sq_le (fun i => readout ν p (P i) R (f i) σ) s)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) ht, integral_finsetSum _ (fun i _ => hi i)]
  have hs : (∑ i, ∫ σ, H i σ ∂ν.val.toMeasure) ≤ ∑ _ : Fin k, C :=
    Finset.sum_le_sum fun i _ => hn _ _ (hm i) (hf i)
  simpa using add_le_add_right hs (1 : ℝ)

end UniqueCFT.Sampling
end
