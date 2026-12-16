module

public import UniqueCFT.Lattice.Even.Bound
public import UniqueCFT.Lattice.TwoPoint.TestSum
import NonzeroQFT.InsertionFiniteWick
import NonzeroQFT.OddMoment
import NonzeroQFT.SelectionGibbs

/-! Labelled pair domination for normalized critical spin moments. The
same bound holds for every physical sampler at a given mesh, including
when distinct sampling points land on the same lattice site. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Sampling

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (spinCorrelation hasFreeBoxWickBound criticalBeta_nonneg spinTupleMoment_eq_zero_of_odd)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState (correlate)

abbrev PairLabel (k : ℕ) := Fin k × Fin 2

/-- Each pairing is counted with the orders of the pairs and of their
endpoints. The prefactor cancels precisely this multiplicity. -/
def pairedSum (k : ℕ) (A : Fin (k * 2) → Fin (k * 2) → ℝ) : ℝ :=
  ((2 : ℝ) ^ k * k.factorial)⁻¹ * ∑ π : Equiv.Perm (PairLabel k),
    ∏ l : Fin k, A (finProdFinEquiv (π (l, 0))) (finProdFinEquiv (π (l, 1)))

theorem pairedSum_mono {k : ℕ} {A B : Fin (k * 2) → Fin (k * 2) → ℝ}
    (ha : ∀ i j, 0 ≤ A i j) (h : ∀ i j, i ≠ j → A i j ≤ B i j) :
    pairedSum k A ≤ pairedSum k B := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro π _
  apply Finset.prod_le_prod₀ (fun _ _ => ha _ _)
  intro i _
  apply h
  intro he
  exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd (π.injective (finProdFinEquiv.injective he)))

theorem spinMomentDensity_odd (ν : CriticalState) (p : NormalizationTest) (a : ℝ)
    {k : ℕ} (hk : Odd k) (z : Fin k → Site) : spinMomentDensity ν p a z = 0 := by
  unfold spinMomentDensity
  have hz : (∫ σ, ∏ i, spinValue σ (z i) ∂ν.val.toMeasure) = 0 := spinTupleMoment_eq_zero_of_odd ν hk z
  rw [hz, zero_div]

/-- The exact labelled Wick sum at any normalization and real mesh. -/
theorem spinMomentDensity_wick (ν : CriticalState) (p : NormalizationTest) (a : ℝ)
    (k : ℕ) (z : Fin (k * 2) → Site) :
    |spinMomentDensity ν p a z| ≤ pairedSum k
      (fun i j => spinCorrelation ν (z j - z i) / normalization ν p a ^ 2) := by
  let e : PairLabel k ≃ Fin (k * 2) := finProdFinEquiv
  have hp (σ : SpinConfiguration) : ∏ i, spinValue σ (z (e i)) =
      ∏ i, spinValue σ (z i) := e.prod_comp fun i => spinValue σ (z i)
  have hpos : 0 ≤ ∫ σ, ∏ i, spinValue σ (z i) ∂ν.val.toMeasure :=
    ConstructiveQFT.Model.Ising3D.ScalingLimit.IsFreeBoundaryState.integral_prod_spinValue_nonneg
      ν.property criticalBeta_nonneg z
  have hw : (∫ σ, ∏ i, spinValue σ (z (e i)) ∂ν.val.toMeasure) ≤
      ((2 : ℝ) ^ k * k.factorial)⁻¹ * ∑ π : Equiv.Perm (PairLabel k),
        ∏ l : Fin k, ∫ σ, spinValue σ (z (e (π (l, 0)))) * spinValue σ (z (e (π (l, 1))))
          ∂ν.val.toMeasure :=
    (hasFreeBoxWickBound criticalBeta_nonneg).hasSpinWickBound ν.property k (z ∘ e)
  simp_rw [hp] at hw
  have hs : normalization ν p a ^ (k * 2) = (normalization ν p a ^ 2) ^ k := by
    rw [← pow_mul, Nat.mul_comm]
  rw [spinMomentDensity, hs, abs_div, abs_of_nonneg hpos, abs_of_nonneg (by positivity)]
  refine (div_le_div_of_nonneg_right hw (by positivity : 0 ≤ (normalization ν p a ^ 2) ^ k)).trans_eq ?_
  have hc (i j : Fin (k * 2)) :
      (∫ σ, spinValue σ (z i) * spinValue σ (z j) ∂ν.val.toMeasure) =
        spinCorrelation ν (z j - z i) := correlate ν _ _
  simp only [hc, pairedSum, Finset.prod_div_distrib, Fin.prod_const, ← Finset.sum_div,
    mul_div_assoc, e]

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {d L : ℝ}

/-- Uniform bound for separated physical positions at every fixed
order. Neither the sampler nor the positions are fixed in advance. -/
theorem sampled_spinMomentDensity_bound (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hK : RepresentsSeparatedMoments μ K) (k : ℕ) (hd : 0 < d) (hL : 0 < L) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ (P : Grid (mesh n)) (x : Config 2 k),
      (∀ i j, i ≠ j → d ≤ ‖x j - x i‖) → (∀ i j, i ≠ j → ‖x j - x i‖ ≤ L) →
        |spinMomentDensity ν p (mesh n) (P.site ∘ x)| ≤ B := by
  obtain ⟨β, C, hβ, _, hc, hb⟩ := pair_bound hμ hK hL
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | hk
  · rw [show k = m * 2 by omega]
    refine ⟨pairedSum m (fun _ _ => C * d ^ (-β)), ?_, ?_⟩
    · unfold pairedSum
      positivity
    filter_upwards [hb] with n hn
    intro P x hx hdiam
    refine (spinMomentDensity_wick ν p _ m _).trans
      (pairedSum_mono (fun i j => pair_nonneg ν p P P (x := x i) (y := x j)) ?_)
    intro i j hij
    have hne : x i ≠ x j := (norm_sub_pos_iff.mp (hd.trans_le (hx i j hij))).symm
    exact (hn P P _ _ hne (hdiam i j hij)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hd (hx i j hij) (by linarith)) hc.le)
  · refine ⟨0, le_rfl, Eventually.of_forall fun _ _ _ _ _ => ?_⟩
    rw [spinMomentDensity_odd ν p _ hk, abs_zero]

theorem floorGrid_latticePoint {a : ℝ} (ha : 0 < a) (z : Site) :
    (floorGrid ha).site (latticePoint a z) = z := by
  funext i
  change ⌊a * (z i : ℝ) / a⌋ = z i
  rw [mul_div_cancel_left₀ _ ha.ne', Int.floor_intCast]

/-- A uniform bound at separated lattice sites, translated or moving
arbitrarily with the spacing. -/
theorem spinMomentDensity_bound (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hK : RepresentsSeparatedMoments μ K) (k : ℕ) (hd : 0 < d) (hL : 0 < L) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ z : Fin k → Site,
      (∀ i j, i ≠ j → d ≤ ‖latticePoint (mesh n) (z j) - latticePoint (mesh n) (z i)‖) →
      (∀ i j, i ≠ j → ‖latticePoint (mesh n) (z j) - latticePoint (mesh n) (z i)‖ ≤ L) →
        |spinMomentDensity ν p (mesh n) z| ≤ B := by
  obtain ⟨B, hb, he⟩ := sampled_spinMomentDensity_bound hμ hK k hd hL
  refine ⟨B, hb, ?_⟩
  filter_upwards [he] with n hn
  intro z hx hdiam
  have ht := hn (floorGrid (hμ.1.1 n)) (latticePoint (mesh n) ∘ z) hx hdiam
  have hi : (floorGrid (hμ.1.1 n)).site ∘ (latticePoint (mesh n) ∘ z) = z :=
    funext fun i => floorGrid_latticePoint _ _
  rwa [hi] at ht

end UniqueCFT.Sampling
end
