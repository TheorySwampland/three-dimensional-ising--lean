module

public import StressTensor.Affine.Replica.Covariance
public import StressTensor.Affine.Replica.Volume
public import StressTensor.Affine.Replica.Main
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Formula (2) with an explicit cubic volume loss, followed by the
simultaneous power choices in (2) and (3). Both consequences use the
same two-replica calculation. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Replica

open Filter QFTModel.Ising3D UniqueCFT.Overlap
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

variable {ν : CriticalState} {D : Finset Site} {κ : Type} [DecidableEq κ]
    {π : ↥D → κ} {b : Site → ℝ} {t t' K : ℝ}

theorem moment_mono (h : t ≤ t') : moment ν π b t ≤ moment ν π b t' := by
  unfold moment
  refine Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun τ _ => ?_
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (abs_nonneg _)))
    (mul_nonneg (prior_nonneg ν D σ) (prior_nonneg ν D τ))

theorem hs_le (ht : 0 < t) (hk : 0 < K) (h : moment ν π b t ≤ K) :
    hilbertSchmidt ν π b ≤ Real.sqrt (2*K) / t := by
  rw [le_div_iff₀ ht, mul_comm]
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity)]
  exact (hs_le_moment ν π b ht.le).trans (mul_le_mul_of_nonneg_left h zero_le_two)

/-- No restriction on how quickly the box radius M grows. -/
theorem high_covariance (ν : CriticalState) {d δ : ℝ} (hd : 0 < d)
    (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ ξ C : ℝ, 0 < ξ ∧ 0 < C ∧ ∀ᶠ s : ℝ in atTop,
      ∀ M : ℝ, 1 ≤ M →
      ∀ (D : Finset Site) (b : Site → ℝ) {κ : Type} [DecidableEq κ]
        (π : ↥D → κ) (bad : Finset ↥D),
        (D.card : ℝ) ≤ M^3 * s^3 →
        (∀ i ∈ D, (b i)^2 ≤ d / varianceScale ν s) →
        (∀ i j, π i = π j → (latticeRadius (i.val - j.val) : ℝ) ≤ 2 * s^(-δ) * s) →
        (bad.card : ℝ) ≤ s^(-δ) * M^3 * s^3 →
        (∀ i j, π i = π j → i ∉ bad → b i.val = b j.val) →
        hilbertSchmidt ν π b ≤ C * M^3 * (s^(-δ))^ξ := by
  obtain ⟨θ, K, ht, hk, h⟩ := volume_exp ν hd hδ hδ'
  refine ⟨θ/δ, Real.sqrt (2*K), by positivity, by positivity, ?_⟩
  filter_upwards [h, eventually_gt_atTop (0:ℝ)] with s he hs
  intro M hm D b κ _ π bad hv hb hπ hbad hgood
  refine (hs_le (by positivity) hk (he M hm D b π bad hv hb hπ hbad hgood)).trans_eq ?_
  rw [← Real.rpow_mul hs.le, neg_mul, mul_div_cancel₀ _ hδ.ne', Real.rpow_neg hs.le,
    div_div_eq_mul_div, div_eq_mul_inv]

/-- Given a small enough growing box, the same exponent works in the
strict covariance threshold and the amplified Laplace bound. -/
theorem simultaneous (ν : CriticalState) {d δ : ℝ} (hd : 0 < d)
    (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ ε θ K : ℝ, 0 < ε ∧ ε < δ ∧ 0 < θ ∧ 0 < K ∧ ∀ᶠ s : ℝ in atTop,
      ∀ M : ℝ, 1 ≤ M → M ≤ s^ε →
      ∀ (D : Finset Site) (b : Site → ℝ) {κ : Type} [DecidableEq κ]
        (π : ↥D → κ) (bad : Finset ↥D),
        (D.card : ℝ) ≤ M^3 * s^3 →
        (∀ i ∈ D, (b i)^2 ≤ d / varianceScale ν s) →
        (∀ i j, π i = π j → (latticeRadius (i.val - j.val) : ℝ) ≤ 2 * s^(-δ) * s) →
        (bad.card : ℝ) ≤ s^(-δ) * M^3 * s^3 →
        (∀ i j, π i = π j → i ∉ bad → b i.val = b j.val) →
        hilbertSchmidt ν π b ≤ s^(-30*θ) ∧ moment ν π b (s^(20*θ)) ≤ K := by
  obtain ⟨ε, θ, K, he, ht, hk, h⟩ := high_exp ν hd hδ hδ'
  refine ⟨min ε (δ/2), θ/2, K, by positivity,
    (min_le_right _ _).trans_lt (by linarith only [hδ]), by positivity, hk, ?_⟩
  filter_upwards [h, eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by positivity : 0 < 5*θ)).eventually
      (eventually_ge_atTop (Real.sqrt (2*K)))] with s hf hs ha
  intro M hm hM D b κ _ π bad hv hb hπ hbad hgood
  have h' := hf M hm (hM.trans (Real.rpow_le_rpow_of_exponent_le hs (min_le_left _ _)))
    D b π bad hv hb hπ hbad hgood
  have hs' := zero_lt_one.trans_le hs
  refine ⟨(hs_le (by positivity) hk h').trans ?_, (moment_mono
    (Real.rpow_le_rpow_of_exponent_le hs (by linarith only [ht]))).trans h'⟩
  refine (div_le_div_of_nonneg_right ha (by positivity : 0 ≤ s^(20*θ))).trans_eq ?_
  rw [← Real.rpow_sub hs']
  ring_nf

end StressTensor.Affine.Replica
end
