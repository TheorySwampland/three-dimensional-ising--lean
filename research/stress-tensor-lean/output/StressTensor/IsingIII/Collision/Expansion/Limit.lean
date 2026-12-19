module

public import StressTensor.IsingIII.Collision.Expansion.Basic

/-! After the cancellation, every term containing two or more midpoint
directions is multiplied by a positive power of the scale. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Collision.Expansion

open QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open Filter MeasureTheory
open scoped Topology ContDiff

variable {m : ℕ} {L : Space [×m]→L[ℝ] ℝ} {F : ℝ → Space [×m]→L[ℝ] ℝ}

theorem tendsto_power_div {k : ℕ} (hk : 2 ≤ k) (c : ℝ) :
    Tendsto (fun t : ℝ => (c * t) ^ k / t) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hp := (ht.pow (k - 1)).const_mul (c ^ k)
  rw [zero_pow (show k - 1 ≠ 0 by omega), mul_zero] at hp
  refine hp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t h
  change 0 < t at h
  rw [pow_sub₀ t h.ne' (by omega), pow_one, mul_pow, div_eq_mul_inv, mul_assoc]

theorem tendsto_coeff {k : ℕ} (hk : 2 ≤ k) : Tendsto (coeff k) (𝓝[>] 0) (𝓝 0) := by
  unfold coeff
  simpa only [one_mul, neg_one_mul, ← sub_div, sub_zero] using
    (tendsto_power_div hk 1).sub (tendsto_power_div hk (-1))

theorem tendsto_pair (hm : Odd m)
    (h : ∀ v, Tendsto (fun t => F t v) (𝓝[>] 0) (𝓝 (L v))) (u v : Fin m → Space) :
    Tendsto (fun t => (F t (fun i => t • u i + v i) + F t (fun i => t • u i - v i)) / t)
      (𝓝[>] 0) (𝓝 (2 * ∑ i, L (Function.update v i (u i)))) := by
  let high := Finset.univ.filter (fun s : Finset (Fin m) => 2 ≤ s.card)
  have hr : Tendsto (fun t => ∑ s ∈ high, coeff s.card t * F t (s.piecewise u v))
      (𝓝[>] 0) (𝓝 (∑ _s ∈ high, (0 : ℝ))) := by
    apply tendsto_finsetSum
    intro s hs
    simpa only [zero_mul] using
      (tendsto_coeff (Finset.mem_filter.mp hs).2).mul (h (s.piecewise u v))
  have hd := (tendsto_finsetSum Finset.univ fun i _ => h (Function.update v i (u i))).const_mul 2
  have hp := hd.add hr
  rw [Finset.sum_const_zero, add_zero] at hp
  refine hp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (odd_pair hm ht (F t) u v).symm

theorem tendsto_remote (hm : 2 ≤ m)
    (h : ∀ v, Tendsto (fun t => F t v) (𝓝[>] 0) (𝓝 (L v))) (u : Fin m → Space) :
    Tendsto (fun t => F t (fun i => (2 * t) • u i) / t) (𝓝[>] 0) (𝓝 0) := by
  have hl := (tendsto_power_div hm 2).mul (h u)
  rw [zero_mul] at hl
  exact hl.congr fun t => by rw [full_scale, div_mul_eq_mul_div]

/-- Each Cartesian word has the same first coefficient rule, with no
choice of a preferred derivative slot. -/
theorem tendsto_word (ho : Odd m) (hm : 2 ≤ m)
    (h : ∀ v, Tendsto (fun t => F t v) (𝓝[>] 0) (𝓝 (L v))) (I : Fin m → Fin 3) :
    Tendsto (fun t => (∑ j : Fin 4, F t (fun i => direction t j (I i))) / t) (𝓝[>] 0)
      (𝓝 (2 * ∑ s, L (Function.update (fun i => axis 1 (I i)) s (axis 0 (I s))))) := by
  have hp := tendsto_pair ho h (fun i => axis 0 (I i)) (fun i => axis 1 (I i))
  have hl := (hp.add (tendsto_remote hm h (fun i => axis 2 (I i)))).add
    (tendsto_remote hm h (fun i => axis 3 (I i)))
  rw [add_zero, add_zero] at hl
  refine hl.congr fun t => ?_
  rw [Fin.sum_univ_four, ← add_div, ← add_div]
  rfl

end StressTensor.IsingIII.Collision.Expansion
end
