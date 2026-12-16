module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith

/-! Passing upper estimates through the moment series. Only the coarse
summable bound needs to be uniform in the order. For the sharper bound
the microscopic cutoff can depend on the order. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open Filter Topology

variable {ι κ : Type*} {l : Filter ι} {S : ι → ℝ} {B T : ℝ}

/-- One-sided Tannery comparison using the excess over a reference series.
Termwise convergence is not assumed. -/
theorem eventually_hasSum_lt {a : ι → κ → ℝ} {b d : κ → ℝ}
    (hs : ∀ᶠ i in l, HasSum (a i) (S i)) (hb : HasSum b B)
    (hb₀ : ∀ k, 0 ≤ b k) (hd : Summable d) (hd₀ : ∀ k, 0 ≤ d k)
    (hu : ∀ᶠ i in l, ∀ k, a i k ≤ d k)
    (hp : ∀ k, ∀ c > b k, ∀ᶠ i in l, a i k ≤ c)
    (ht : B < T) : ∀ᶠ i in l, S i < T := by
  let e : ι → κ → ℝ := fun i k => max (a i k - b k) 0
  have he : ∀ᶠ i in l, ∀ k, ‖e i k‖ ≤ d k := by
    filter_upwards [hu] with i hi
    intro k
    rw [Real.norm_of_nonneg (show 0 ≤ e i k from le_max_right _ _)]
    exact max_le ((sub_le_self _ (hb₀ k)).trans (hi k)) (hd₀ k)
  have hp' (k : κ) : Tendsto (fun i => e i k) l (𝓝 0) := by
    rw [tendsto_order]
    constructor
    · exact fun _ hc => Eventually.of_forall fun _ => hc.trans_le (le_max_right _ _)
    · intro c hc
      filter_upwards [hp k (b k + c / 2) (by linarith)] with i hi
      exact max_lt (by linarith) hc
  have hz : Tendsto (fun i => ∑' k, e i k) l (𝓝 0) := by
    simpa only [tsum_zero] using
      (tendsto_tsum_of_dominated_convergence (f := e) (g := fun _ => (0 : ℝ)) hd hp' he)
  filter_upwards [hs, he, hz.eventually (gt_mem_nhds (sub_pos.mpr ht))]
    with i hi hj hk
  have hsum := (hd.of_norm_bounded hj).hasSum
  refine lt_of_le_of_lt (hasSum_le (fun k => ?_) hi (hb.add hsum)) ?_
  · change a i k ≤ b k + max (a i k - b k) 0
    linarith [le_max_left (a i k - b k) 0]
  · exact lt_sub_iff_add_lt'.mp hk

variable {a : ι → ℕ → ℝ} {K A θ r : ℝ}

/-- The factorial normalization is cancelled before summing. The coarse
and sharp geometric series may have different ratios. -/
theorem eventually_factorial_series_lt
    (hs : ∀ᶠ i in l, HasSum (fun n => a i n / n.factorial) (S i))
    (hK : 0 ≤ K) (hθ : 0 ≤ θ) (hθ' : θ < 1)
    (hA : 0 ≤ A) (hr : 0 ≤ r) (hr' : r < 1)
    (hu : ∀ᶠ i in l, ∀ n, a i n ≤ K * θ ^ n * n.factorial)
    (hp : ∀ n, ∀ c > A * r ^ n * n.factorial, ∀ᶠ i in l, a i n ≤ c)
    (ht : A / (1 - r) < T) : ∀ᶠ i in l, S i < T := by
  have hb : HasSum (fun n : ℕ => A * r ^ n) (A / (1 - r)) := by
    simpa only [div_eq_mul_inv] using (hasSum_geometric_of_lt_one hr hr').mul_left A
  apply eventually_hasSum_lt (a := fun i n => a i n / n.factorial) hs hb
    (fun _ => by positivity) ((summable_geometric_of_lt_one hθ hθ').mul_left K)
    (fun _ => by positivity) _ _ ht
  · filter_upwards [hu] with i hi
    exact fun n => (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))).mpr (hi n)
  · intro n c hc
    have hn : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    filter_upwards [hp n (c * n.factorial) (mul_lt_mul_of_pos_right hc hn)] with i hi
    exact (div_le_iff₀ hn).mpr hi

/-- The uniform tail also supplies the boundedness needed to interpret
the per-order hypotheses literally as limsup estimates. -/
theorem eventually_factorial_series_lt_of_limsup
    (hs : ∀ᶠ i in l, HasSum (fun n => a i n / n.factorial) (S i))
    (hK : 0 ≤ K) (hθ : 0 ≤ θ) (hθ' : θ < 1)
    (hA : 0 ≤ A) (hr : 0 ≤ r) (hr' : r < 1)
    (hu : ∀ᶠ i in l, ∀ n, a i n ≤ K * θ ^ n * n.factorial)
    (hp : ∀ n, limsup (fun i => a i n) l ≤ A * r ^ n * n.factorial)
    (ht : A / (1 - r) < T) : ∀ᶠ i in l, S i < T := by
  refine eventually_factorial_series_lt hs hK hθ hθ' hA hr hr' hu ?_ ht
  intro n c hc
  have hb : IsBoundedUnder (· ≤ ·) l (fun i => a i n) :=
    ⟨_, hu.mono fun i hi => hi n⟩
  exact (eventually_lt_of_limsup_lt ((hp n).trans_lt hc) hb).mono fun _ hi => hi.le

end UniqueCFT.Observation
end
