module

public import UniqueCFT.Lattice.Transfer.Screen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The Gaussian replacement contracts the square integral in the
original critical spin law. Both posterior draws use the same prior. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Collar

open MeasureTheory Entropy Mixing
open Entropy.Transfer (pair triple)
open ConstructiveQFT.Model.Ising3D.ScalingLimit

open ProbabilityTheory UniqueCFT.Transfer
open Entropy.Transfer (Averaging)
open Observation

variable {E X U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype X]
    {p : X → ℝ} (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (S : X → E)

include hp h1 in
private lemma posterior_sq (f : X → ℝ) (y : E) :
    Mixture.mean p S f y ^ 2 ≤ Mixture.mean p S (f * f) y := by
  let q := Mixture.posterior p S y
  let m := Mixture.mean p S f y
  have ha : ∑ i, q i = 1 := Mixture.sum_posterior p S hp h1 y
  have hb : ∑ i, q i * f i = m := rfl
  have hh : 0 ≤ ∑ i, (q i * (f i * f i) - q i * f i * (2*m) + q i * m^2) :=
    Finset.sum_nonneg fun i _ => by
      convert mul_nonneg (Mixture.posterior_nonneg p S hp h1 y i) (sq_nonneg (f i - m)) using 1
      dsimp only [q]
      ring
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, ha, hb] at hh
  change m ^ 2 ≤ ∑ i, q i * (f i * f i)
  linarith only [hh]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

include hp h1 in
theorem resample_sq {f : X → ℝ} (hf : ∀ i, |f i| ≤ 1) :
    (∑ i, p i * resample p S (S i) f ^ 2) ≤ ∑ i, p i * f i ^ 2 := by
  let g (i : X) := resample p S (S i) f
  have hg (i : X) : |g i| ≤ 1 := resample_bound hp h1 S (S i) hf
  have h : 2 * (∑ i, p i * g i * g i) ≤
      ∑ i, (p * (f*f)) i + ∑ i, (p * (g*g)) i := by
    rw [← Mixture.integral_density (p * (f*f)) S, ← Mixture.integral_density (p * (g*g)) S,
      ← integral_add (Mixture.integrable_density _ _) (Mixture.integrable_density _ _)]
    have he : ∑ i, p i * g i * g i =
        ∫ y, Sharp.posteriorProduct p S f g y ∂stdGaussian E := resample_pair hp h1 S hf g
    rw [he, ← integral_const_mul]
    refine integral_mono ((Sharp.integrable_posteriorProduct hp h1 hf hg S).const_mul _)
      ((Mixture.integrable_density _ _).add (Mixture.integrable_density _ _)) ?_
    intro y
    change 2 * Sharp.posteriorProduct p S f g y ≤ Mixture.density _ _ y + Mixture.density _ _ y
    rw [Sharp.posteriorProduct_eq hp h1, ← weighted_mean hp h1 S (f*f),
      ← weighted_mean hp h1 S (g*g), ← mul_add]
    calc
      _ = Mixture.density p S y * (2 * Mixture.mean p S f y * Mixture.mean p S g y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by linarith only [posterior_sq hp h1 S f y, posterior_sq hp h1 S g y,
          sq_nonneg (Mixture.mean p S f y - Mixture.mean p S g y)])
        (Mixture.density_pos p S hp h1 y).le
  change (∑ i, p i * g i ^ 2) ≤ _
  simp only [Pi.mul_apply, sq, mul_assoc] at h ⊢
  linarith only [h]

theorem spinAverage_sq (ν : CriticalState) {K : Finset Site} {s : SpinConfiguration → E}
    {a : SpinConfiguration → U} (hs : Reads K s) (ha : Reads K a)
    {f : U → ℝ} (hf : ∀ i, |f i| ≤ 1) :
    (∫ σ, ((spinAverage ν K s a).value (s σ) f)^2 ∂ν.val.toMeasure) ≤
      ∫ σ, f (a σ)^2 ∂ν.val.toMeasure := by
  let r := spinAverage ν K s a
  have he (σ : SpinConfiguration) :
      r.value (s σ) f ^ 2 = r.value (record s (readPattern K σ)) f ^ 2 := by rw [hs.record_eq]
  have he' (σ : SpinConfiguration) :
      f (a σ)^2 = f (record a (readPattern K σ))^2 := by rw [ha.record_eq]
  change (∫ σ, r.value (s σ) f ^ 2 ∂ν.val.toMeasure) ≤ _
  simp_rw [he, he']
  rw [integral_record ν K (fun x => r.value (record s x) f ^ 2),
    integral_record ν K (fun x => f (record a x)^2)]
  exact resample_sq (p := atom ν K) (fun _ => measureReal_nonneg) (Entropy.Transfer.sum_pattern ν.val K)
    (record s) (f := f ∘ record a) (fun i => hf _)

end UniqueCFT.Report.Collar
end
