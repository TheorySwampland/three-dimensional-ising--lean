module

public import StressTensor.IsingIII.Score.Family.SelectScale
public import StressTensor.IsingIII.Score.Estimate
import StressTensor.Measurement.Axis
import Mathlib.Topology.Order.AtTopBotIxx

/-! For finitely many distinct centers the two absolute row bounds, the
linear covariance bound and the signed average response are all obtained on
tails of the same positive scale filter. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology
open StressTensor.Shear.Fusion (transport)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
  {R : WightmanFamily 2} {Δ : ℝ} {v : Fin 3 → RealTest}
variable {m : ℕ} {p : Fin m → Point 2} {f g : RealTest}

/-- All the rows of one magnetic covariance matrix are bounded by its
fixed diagonal entry plus one, with no dependence on the number of centers. -/
theorem normalized_rows (h : IsMagneticCFTLimit ν z μ R Δ) (hf : Window f)
    (hp : Function.Injective p) (hm : 0 < m) :
    ∀ᶠ s : Set.Ioi (0 : ℝ) in atBot, ∀ i,
      ∑ j, |mixedMoment μ ![normalizedProbe Δ (p i) s.property f,
        normalizedProbe Δ (p j) s.property f]| ≤ |mixedMoment μ ![f, f]| + 1 := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have ho : ∀ᶠ s : Set.Ioi (0 : ℝ) in atBot, ∀ i j, i ≠ j →
      |mixedMoment μ ![normalizedProbe Δ (p i) s.property f,
        normalizedProbe Δ (p j) s.property f]| ≤ (m : ℝ)⁻¹ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ hne => (hne hij).elim
    have ht := (cross_zero h (Measurement.dimension_pos h) (hp.ne hij)
      hf.compact hf.compact hf.nonneg hf.nonneg hf.mass hf.mass).abs
    rw [abs_zero] at ht
    filter_upwards [ht.eventually_lt_const (inv_pos.mpr hm')] with s hs _
    rw [normalized_pair]
    exact hs.le
  filter_upwards [ho] with s hs i
  calc
    _ ≤ ∑ j : Fin m, ((if i = j then |mixedMoment μ ![f, f]| else 0) + (m : ℝ)⁻¹) := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hij : i = j
      · subst j
        rw [ite_eq_left (rfl : i = i), normalized_pair, pair_transport h]
        exact le_add_of_nonneg_right (inv_pos.mpr hm').le
      rw [ite_eq_right hij, zero_add]
      exact hs i j hij
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hm'.ne', ite_eq_left (Finset.mem_univ i)]

/-- The covariance sum of the pair products is at most linear in the
number of centers. The coefficient uses just the original two profiles. -/
theorem normalized_covariance (h : IsMagneticCFTLimit ν z μ R Δ)
    (hf : Window f) (hg : Window g) (hp : Function.Injective p) (hm : 0 < m) :
    ∀ᶠ s : Set.Ioi (0 : ℝ) in atBot,
      (∑ i, ∑ j, gram μ (normalizedProbe Δ (p i) s.property f)
        (normalizedProbe Δ (p i) s.property g) (normalizedProbe Δ (p j) s.property f)
        (normalizedProbe Δ (p j) s.property g)) ≤ (m : ℝ) * (crossing μ f g f g + 1) := by
  filter_upwards [gram_off_diagonal h hf hg hp (inv_pos.mpr (Nat.cast_pos.mpr hm))] with s hs
  refine matrix_bound hm _ ?_ ?_
  · intro i
    rw [normalized_gram]
    exact gram_diagonal h hf hg (p i) s.property
  intro i j hij
  rw [normalized_gram]
  exact hs i j hij

private theorem signed_average {d b : ℝ} (hd : d = 1 ∨ d = -1) (hm : 0 < m)
    (a : Fin m → ℝ) (ha : ∀ i, b ≤ d * a i) : b ≤ |(m : ℝ)⁻¹ * ∑ i, a i| := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsum : (m : ℝ) * b ≤ d * ∑ i, a i := by
    rw [Finset.mul_sum]
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => ha i)
  have he := mul_le_mul_of_nonneg_left hsum (inv_pos.mpr hm').le
  rw [← mul_assoc, inv_mul_cancel₀ hm'.ne', one_mul, mul_left_comm _ d] at he
  refine he.trans ?_
  rcases hd with rfl | rfl
  · rw [one_mul]
    exact le_abs_self _
  rw [neg_one_mul]
  exact neg_le_abs _

/-- A single common sign prevents cancellation in the average response. -/
theorem normalized_lower (h : IsMagneticCFTLimit ν z μ R Δ)
    {d c : ℝ} (hd : d = 1 ∨ d = -1) (hm : 0 < m)
    (hw : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ hs : 0 < s, ∀ i : Fin m,
      c * mixedMoment μ ![transport (p i) hs f, transport (p i) hs g] ≤
        d * response μ Δ v (transport (p i) hs f) (transport (p i) hs g)) :
    ∀ᶠ s : Set.Ioi (0 : ℝ) in atBot,
      c * mixedMoment μ ![f, g] ≤ |(m : ℝ)⁻¹ *
        ∑ i, response μ Δ v (normalizedProbe Δ (p i) s.property f)
          (normalizedProbe Δ (p i) s.property g)| := by
  have ht : Tendsto (fun s : Set.Ioi (0 : ℝ) => s.val) atBot (𝓝[>] 0) :=
    (map_coe_Ioi_atBot (0 : ℝ)).le
  filter_upwards [ht.eventually hw] with s hs
  refine signed_average hd hm _ fun i => ?_
  rw [normalized_response, ← pair_transport h (p i) s.property f g,
    mul_left_comm c, mul_left_comm d]
  exact mul_le_mul_of_nonneg_left (hs s.property i) (Real.rpow_pos_of_pos s.property _).le

end StressTensor.IsingIII.Score
end
