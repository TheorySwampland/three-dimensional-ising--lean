module

public import UniqueCFT.Entropy.Strip.Lower.Canonical

/-! Choosing and repeating one long finite block. The two end losses,
the empty gap and the partition error are simultaneously negligible.
The target may have either sign. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Set MeasureTheory Filter
open scoped Topology

variable {C ζ η θ u P : ℝ}

/-- For a large enough aspect ratio, the lattice partition estimate
exceeds the desired score by all costs of repeating its rectangle. -/
theorem exists_repeat_budget (hu : 0 < u) (ht : 0 < θ) (hζη : ζ < η) (C : ℝ) :
    ∃ m : ℝ, 8 ≤ m ∧
      ζ * ((m^2+m+2*θ)*u + m) + 2*C*(3 + (m^2+m+2*θ)*u/m) <
        (η - 50*C/(m*θ*u)) * (m^2*u) := by
  let d := 2*θ*u
  have htend := tendsto_inverse_cubic ζ ((ζ*(u+1) + 2*C*u)/u)
    ((ζ*d + 2*C*(3+u))/u) (2*C*d/u)
  have herr : Tendsto (fun m : ℝ => 50*C/(m*θ*u)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (((tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop).atTop_mul_const
      ht).atTop_mul_const hu)
  have hsum := htend.add herr
  rw [add_zero] at hsum
  obtain ⟨m, hm, hh⟩ := ((eventually_ge_atTop (8 : ℝ)).and
    (hsum.eventually_lt_const hζη)).exists
  have hm' : 0 < m := by linarith
  refine ⟨m, hm, ?_⟩
  rw [← div_lt_iff₀ (by positivity : 0 < m^2*u), lt_sub_iff_add_lt]
  refine lt_of_eq_of_lt ?_ hh
  dsimp only [d]
  field_simp
  ring

/-- An integer number of full periods attains any strict lower
target, even after discarding a prescribed boundary margin. -/
theorem eventually_fill (hp : 0 < P) (hζη : ζ < η) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, ∃ k : ℕ, 0 < k ∧ (k : ℝ) * P ≤ L-δ ∧
      ζ * L < (k : ℝ) * (η * P) := by
  let a := max η 0 * (P+δ)
  filter_upwards [eventually_gt_atTop (P+δ), eventually_gt_atTop (a / (η-ζ))]
    with L hL hgap
  let k := ⌊(L-δ)/P⌋₊
  have hl : 0 < L-δ := by linarith only [hp, hL]
  have hlo : (k : ℝ) * P ≤ L-δ := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg hl.le hp.le))
  have hhi : L-δ < ((k : ℝ)+1)*P := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  have hk : 0 < (k : ℝ) := by
    apply pos_of_mul_pos_left _ hp.le
    linarith only [hhi, hL]
  refine ⟨k, Nat.cast_pos.mp hk, hlo, ?_⟩
  rw [div_lt_iff₀ (sub_pos.mpr hζη)] at hgap
  have hb : η * (L - (k : ℝ)*P) ≤ a :=
    mul_le_mul (le_max_left _ _) (by linarith only [hhi])
      (by linarith only [hlo, hδ]) (le_max_right _ _)
  linarith only [hgap, hb]

end UniqueCFT.Entropy.Sweep
end
