module

public import UniqueCFT.Entropy.Strip.Lower.Approximation

/-! A length limit for approximately superadditive rows. Repeated
blocks may leave arbitrary positive gaps above a fixed threshold.
Only a linear bound for long rows is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Set MeasureTheory Filter
open scoped Topology

/-- Lower rate recorded by one block of length W and gap g. -/
def blockScore (F : ℝ → ℝ) (D C W g : ℝ) : ℝ :=
  (F W - 2*C*(3 + max D W / g)) / (W + g)

/-- Inputs to the length limit. The empty row may be used in the
floor estimate, so length monotonicity includes zero. -/
structure RowLaw (F : ℝ → ℝ) (D C d : ℝ) : Prop where
  nonneg : ∀ L : ℝ, 0 ≤ L → 0 ≤ F L
  mono : MonotoneOn F (Ici 0)
  repeat_le : ∀ W g : ℝ, 0 < W → 0 < g → d ≤ g → ∀ n : ℕ,
    (n : ℝ) * (F W - 2*C*(3 + max D W / g)) ≤ F (n * (W+g))
  linear : ∃ A B : ℝ, ∀ᶠ L : ℝ in atTop, F L ≤ A*L+B

variable {F : ℝ → ℝ} {D C d W g ζ : ℝ}

/-- All one-block scores allowed at the microscopic threshold. -/
def blockScores (F : ℝ → ℝ) (D C d : ℝ) : Set ℝ :=
  {x | ∃ W g : ℝ, 0 < W ∧ 0 < g ∧ d ≤ g ∧ blockScore F D C W g = x}

private theorem scores_nonempty (F : ℝ → ℝ) (D C d : ℝ) :
    (blockScores F D C d).Nonempty :=
  ⟨_, 1, max 1 d, by norm_num, zero_lt_one.trans_le (le_max_left _ _), le_max_right _ _, rfl⟩

/-- The finite floor count contributes at most one lost block. -/
theorem RowLaw.floor_lower (h : RowLaw F D C d) (hW : 0 < W) (hg : 0 < g)
    (hd : d ≤ g) (hζ : ζ < blockScore F D C W g) :
    ∀ᶠ L : ℝ in atTop, ζ < F L / L := by
  by_cases hz : ζ < 0
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    exact hz.trans_le (div_nonneg (h.nonneg L hL.le) hL.le)
  let p := F W - 2*C*(3 + max D W / g)
  have hp : 0 < p := by
    have ht : 0 < p / (W + g) := (not_lt.mp hz).trans_lt hζ
    simpa only [zero_mul] using (lt_div_iff₀ (add_pos hW hg)).mp ht
  have hgap : 0 < p / (W+g) - ζ := sub_pos.mpr hζ
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (p / (p / (W+g) - ζ))]
    with L hL ht
  let n := ⌊L / (W+g)⌋₊
  have hlow : (n : ℝ) * (W+g) ≤ L :=
    (le_div_iff₀ (add_pos hW hg)).mp (Nat.floor_le (by positivity))
  have hhigh : L / (W+g) < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsum := (h.repeat_le W g hW hg hd n).trans
    (h.mono (show (n : ℝ)*(W+g) ∈ Ici (0 : ℝ) from by
      exact mul_nonneg (Nat.cast_nonneg _) (add_pos hW hg).le) hL.le hlow)
  rw [lt_div_iff₀ hL]
  refine lt_of_lt_of_le ?_ hsum
  change ζ * L < (n : ℝ) * p
  rw [div_lt_iff₀ hgap] at ht
  have h₁ := mul_lt_mul_of_pos_right hhigh hp
  rw [show L / (W+g) * p = L * (p / (W+g)) by ring] at h₁
  linarith only [ht, h₁]

/-- Any linear upper bound on long rows controls each block score. -/
theorem RowLaw.score_le (h : RowLaw F D C d) (hW : 0 < W) (hg : 0 < g)
    (hd : d ≤ g) {A B : ℝ} (hu : ∀ᶠ L : ℝ in atTop, F L ≤ A*L+B) :
    blockScore F D C W g ≤ A := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) * (W+g)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (add_pos hW hg)
  apply ge_of_tendsto ((tendsto_affine_div A B).comp ht)
  filter_upwards [eventually_gt_atTop (0 : ℕ), ht.eventually hu] with n hn hL
  have he := div_le_div_of_nonneg_right ((h.repeat_le W g hW hg hd n).trans hL)
    (by positivity : 0 ≤ (n : ℝ) * (W+g))
  rw [mul_div_mul_left _ _ (by positivity : (n : ℝ) ≠ 0)] at he
  exact he

private theorem scores_bdd (h : RowLaw F D C d) : BddAbove (blockScores F D C d) := by
  obtain ⟨A, B, hu⟩ := h.linear
  refine ⟨A, ?_⟩
  rintro _ ⟨W, g, hW, hg, hd, rfl⟩
  exact h.score_le hW hg hd hu

/-- A uniform upper approximation by choosing a fixed large gap and
then taking the row length to infinity. -/
theorem eventual_rate_upper {q η : ℝ} (hu : ∀ W g : ℝ, 0 < W → 0 < g → d ≤ g →
    F W ≤ q * (W + g) + 2*C*(3 + max D W / g)) (he : q < η) :
    ∀ᶠ W : ℝ in atTop, F W / W < η := by
  have hl : Tendsto (fun g : ℝ => q + 2*C/g) atTop (𝓝 q) := by
    simpa only [add_zero] using ((tendsto_const_nhds.div_atTop tendsto_id :
      Tendsto (fun g : ℝ => 2*C/g) atTop (𝓝 0)).const_add q)
  obtain ⟨g, hg, hd, hge⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((eventually_ge_atTop d).and (hl.eventually_lt_const he))).exists
  have ht := (tendsto_affine_div _ (q*g+6*C)).eventually_lt_const hge
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop D, ht] with W hW hD hw
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right (hu W g hW hg hd) hW.le) ?_
  rw [max_eq_right hD]
  refine lt_of_eq_of_lt ?_ hw
  ring

/-- The long-row rate is the supremum of all finite separated scores. -/
theorem RowLaw.tendsto_sup (h : RowLaw F D C d) :
    Tendsto (fun L : ℝ => F L / L) atTop (𝓝 (sSup (blockScores F D C d))) := by
  apply tendsto_order.mpr
  constructor
  · intro ζ hζ
    obtain ⟨_, ⟨W, g, hW, hg, hd, rfl⟩, ht⟩ :=
      exists_lt_of_lt_csSup (scores_nonempty F D C d) hζ
    exact h.floor_lower hW hg hd ht
  · intro η hη
    refine eventual_rate_upper (C := C) (d := d) (D := D) ?_ hη
    intro W g hW hg hd
    rw [← sub_le_iff_le_add, ← div_le_iff₀ (add_pos hW hg)]
    exact le_csSup (scores_bdd h) ⟨W, g, hW, hg, hd, rfl⟩

theorem RowLaw.tendsto (h : RowLaw F D C d) :
    Tendsto (fun L : ℝ => F L / L) atTop (𝓝 (limUnder atTop (fun L : ℝ => F L / L))) := by
  rw [h.tendsto_sup.limUnder_eq]
  exact h.tendsto_sup

end UniqueCFT.Entropy.Sweep
end
