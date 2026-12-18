module

public import StressTensor.Ward.Bound
public import StressTensor.Ward.Multilinear
public import UniqueCFT.Observation.Entropy.Sum

/-! Dimension-independent bounds for every finite magnetic order. A
zero signal specializes the established noisy report bound to pure
Gaussian noise. Taking positive majorants down to zero retains the
exact homogeneous gain in every vanishing slot. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Remote

open Filter MeasureTheory ProbabilityTheory
open UniqueCFT.Observation
open StressTensor.Ward (polynomial polynomial_wick powerCost)
open scoped Topology ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {m d : ℕ} {B : ℝ}

theorem polynomial_mem (q : Fin m → E) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (polynomial q Finset.univ) p (stdGaussian E) := by
  simpa only [add_zero] using (polynomial_wick q Finset.univ).moments 0 p hp

theorem polynomial_integrable (q : Fin m → E) (d : ℕ) :
    Integrable (fun y => |polynomial q Finset.univ y|^d) (stdGaussian E) := by
  simpa only [Real.norm_eq_abs] using (polynomial_mem q d (by simp)).integrable_norm_pow'

theorem polynomial_power_pos (q : Fin m → E) (hd : 0 < d)
    {u : Fin m → ℝ} (hu : ∀ i, 0 < u i) (hq : ∀ i, ‖q i‖ ≤ u i) :
    (∫ y, |polynomial q Finset.univ y| ^ d ∂stdGaussian E) ≤
      powerCost m d * (∏ i, u i) ^ d := by
  let p : Unit → ℝ := fun _ => 1
  let S : Unit → E := fun _ => 0
  have hp : ∀ i, 0 ≤ p i := fun _ => zero_le_one
  have h1 : ∑ i, p i = 1 := by simp [p]
  have ht : ∀ i, (∑ ω, p ω * |⟪q i, S ω⟫|^(d*(m+1))) ≤ u i ^ (d*(m+1)) := by
    intro i
    have hn : 0 < d*(m+1) := Nat.mul_pos hd (Nat.succ_pos _)
    simpa [p,S,zero_pow hn.ne'] using pow_nonneg (hu i).le (d*(m+1))
  have h := Ward.readout_power p S hp h1 d hd q u hu hq ht
  have hm : Measurable (fun y => |polynomial q Finset.univ y| ^ d) :=
    ((polynomial_wick q Finset.univ).cont.abs.pow d).measurable
  rw [integral_report p S hp h1 _ hm (fun _ => by
    simpa only [S, add_zero] using polynomial_integrable q d)] at h
  simpa [p,S] using h

theorem polynomial_power (q : Fin m → E) (hd : 0 < d)
    {u : Fin m → ℝ} (hq : ∀ i, ‖q i‖ ≤ u i) :
    (∫ y, |polynomial q Finset.univ y| ^ d ∂stdGaussian E) ≤
      powerCost m d * (∏ i, u i) ^ d := by
  let f := fun t : ℝ => powerCost m d * (∏ i, (u i+t)) ^ d
  have hc : Continuous f := by unfold f; fun_prop
  have hf : Tendsto f (𝓝[>] 0) (𝓝 (powerCost m d * (∏ i, u i)^d)) := by
    simpa only [f, add_zero] using (hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  refine ge_of_tendsto hf ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact polynomial_power_pos q hd (u := fun i => u i+t)
    (fun i => add_pos_of_nonneg_of_pos ((norm_nonneg _).trans (hq i)) ht)
    (fun i => (hq i).trans (le_add_of_nonneg_right (le_of_lt ht)))

theorem polynomial_eighth (q : Fin m → E) (hb : 0 < B) (hq : ∀ i, ‖q i‖ ≤ B) :
    (∫ y, (polynomial q Finset.univ y)^8 ∂stdGaussian E) ≤
      powerCost m 8 * (B^m)^8 := by
  simpa only [Even.pow_abs (by decide : Even 8), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] using polynomial_power_pos q (d := 8) (u := fun _ => B)
      (by decide) (fun _ => hb) hq

theorem polynomial_high (q : Fin m → E) (hb : 0 < B) (hq : ∀ i, ‖q i‖ ≤ B) :
    L2Bound (stdGaussian E) (fun y => (polynomial q Finset.univ y)^4)
      (Real.sqrt (powerCost m 8 * (B^m)^8)) := by
  have he := polynomial_eighth q hb hq
  have hp : 0 ≤ powerCost m 8 * (B^m)^8 :=
    (integral_nonneg fun _ => Even.pow_nonneg (by decide : Even 8) _).trans he
  apply L2Bound.of_integral_le _ (Real.sqrt_nonneg _)
  · rw [Real.sq_sqrt hp]
    simpa only [← pow_mul,show 4*2 = (8:ℕ) from rfl] using he
  apply (memLp_two_iff_integrable_sq
    ((polynomial_wick q Finset.univ).cont.pow 4).aestronglyMeasurable).mpr
  simpa only [Pi.pow_apply, ← pow_mul, show 4*2 = (8:ℕ) from rfl,
    Even.pow_abs (by decide : Even 8)] using polynomial_integrable q 8

end StressTensor.Local.Remote
end
