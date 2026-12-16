module

public import UniqueCFT.Entropy.Strip.Lower.Gap

/-! A finite window bound from separated repetition, and the upper
estimate for the quadratic-length, linear-depth family used by the
strip partition. The continuum inputs are independent of the grid. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Set MeasureTheory Filter
open scoped Topology

variable {J : ℝ → ℝ → ℝ → ℝ} {i : ℝ → ℝ} {C θ w ξ η : ℝ}

/-- Every bounded rectangle can be repeated with a positive gap.
Equivalently, its cost above the asymptotic bulk rate is bounded by
the empty gap and the two same-side correlations. -/
def RectangleEnvelope (J : ℝ → ℝ → ℝ → ℝ) (i : ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ D W z g : ℝ, 0 < D → 0 < W → 0 < z → 0 < g →
    J D W z ≤ i z * (W + g) + 2 * C * (3 + max D W / g)

/-- A separated row of actual finite pairs with bounded end losses. -/
def SeparatedBlocks (J : ℝ → ℝ → ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ D W z g : ℝ, 0 < D → 0 < W → 0 < z → 0 < g → ∀ n : ℕ,
    (n : ℝ) * (J D W z - 2 * C * (3 + max D W / g)) ≤ J D (n * (W+g)) z

/-- One-sided convergence of fixed-depth rates is enough to price each
individual block by the full rate. -/
theorem SeparatedBlocks.envelope (h : SeparatedBlocks J C)
    (hu : ∀ D z : ℝ, 0 < D → 0 < z → ∀ u : ℝ, i z < u →
      ∀ᶠ L : ℝ in atTop, J D L z / L < u) : RectangleEnvelope J i C := by
  intro D W z g hD hW hz hg
  rw [← sub_le_iff_le_add, ← div_le_iff₀ (add_pos hW hg)]
  by_contra! hlt
  obtain ⟨u, hu₁, hu₂⟩ := exists_between hlt
  have ht : Tendsto (fun n : ℕ => (n : ℝ) * (W+g)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (add_pos hW hg)
  obtain ⟨n, hn, hn'⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (ht.eventually (hu D z hD hz u hu₁))).exists
  have he := div_le_div_of_nonneg_right (h D W z g hD hW hz hg n)
    (by positivity : 0 ≤ (n : ℝ) * (W+g))
  rw [mul_div_mul_left _ _ (by positivity : (n : ℝ) ≠ 0)] at he
  exact hu₂.not_ge (he.trans hn'.le)

/-- The error terms incurred by a square-root gap vanish at long length. -/
theorem tendsto_inverse_cubic (a b c d : ℝ) :
    Tendsto (fun m : ℝ => a + b/m + c/m^2 + d/m^3) atTop (𝓝 a) := by
  have hz (x : ℝ) (k : ℕ) (hk : k ≠ 0) :
      Tendsto (fun m : ℝ => x / m^k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop hk)
  simpa only [add_zero, pow_one] using
    (((hz b 1 (by decide)).const_add a).add (hz c 2 (by decide))).add (hz d 3 (by decide))

/-- Only an eventual upper estimate is needed for the partition
argument. The auxiliary repetition gap is `m`. -/
theorem eventually_diagonal_upper (h : RectangleEnvelope J i C) (hw : 0 < w)
    (hz : 0 < (1-2*θ)*w-2*ξ) (hη : i ((1-2*θ)*w-2*ξ) < η) :
    ∀ᶠ m : ℝ in atTop, J ((m+2*θ)*w+2*ξ) ((m^2+m+2*θ)*w+2*ξ) ((1-2*θ)*w-2*ξ) /
      (m^2*w) < η := by
  let z := (1-2*θ)*w-2*ξ
  let d := 2*θ*w + 2*ξ
  have ht := tendsto_inverse_cubic (i z) ((i z * (w+1) + 2*C*w)/w)
    ((i z*d + 2*C*(3+w))/w) (2*C*d/w)
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (-d/w),
    ht.eventually_lt_const hη] with m hm hm' hlim
  have hD : 0 < (m+2*θ)*w+2*ξ := by
    rw [div_lt_iff₀ hw] at hm'
    dsimp only [d] at hm'
    linarith only [hm']
  have hc : (m+2*θ)*w+2*ξ ≤ (m^2+m+2*θ)*w+2*ξ := by
    linarith only [mul_nonneg (sq_nonneg m) hw.le]
  have hu := h _ _ _ m hD (hD.trans_le hc) hz hm
  rw [max_eq_right hc] at hu
  refine (div_le_div_of_nonneg_right hu (by positivity : 0 ≤ m^2*w)).trans_lt ?_
  refine lt_of_eq_of_lt ?_ hlim
  dsimp only [d, z]
  field_simp
  ring

end UniqueCFT.Entropy.Sweep
end
