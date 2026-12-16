module

public import UniqueCFT.Entropy.Strip.Offset
import Mathlib.Tactic.FunProp

/-! Lower comparison with a single finite continuum score. The
lattice width is reduced by a small amount to leave the continuum gap
unchanged. Lattice stability pays for this adjustment. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Set MeasureTheory Filter
open scoped Topology

/-- All finite scores, allowing arbitrary positive depths and gaps. -/
def scoreSet (J : ℝ → ℝ → ℝ → ℝ) (A w : ℝ) : Set ℝ :=
  {q | ∃ D W g : ℝ, 0 < D ∧ 0 < W ∧ 0 < g ∧
    blockScore (fun L => J D L w) D A W g = q}

/-- A candidate strip rate based solely on bounded window readings. -/
def scoreRate (J : ℝ → ℝ → ℝ → ℝ) (A w : ℝ) : ℝ := sSup (scoreSet J A w)

theorem scoreSet_nonempty (J : ℝ → ℝ → ℝ → ℝ) (A w : ℝ) :
    (scoreSet J A w).Nonempty :=
  ⟨_, 1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one, rfl⟩

variable {S : Finset Site → ℝ} {b C d A w q ζ : ℝ}
    {J : ℝ → ℝ → ℝ → ℝ} {N : ℕ → ℝ}

private theorem score_margin {D W g v y : ℝ} (hw : 0 < w) (hy : ζ < y) (K : ℝ)
    (h : y * (W + g) + 2*A*(3 + max D W / g) < v) :
    ∃ ε : ℝ, 0 < ε ∧ 4*ε < w ∧ K*(2*ε) < y-ζ ∧
      y * (W+2*ε+g) + 2*A*(3 + max (D+2*ε) (W+2*ε) / g) < v := by
  let f := fun ε : ℝ => y * (W+2*ε+g) + 2*A*(3 + max (D+2*ε) (W+2*ε) / g)
  have hf : Continuous f := by unfold f; fun_prop
  have ht : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have h₁ : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have h₂ : Tendsto (fun ε : ℝ => 4*ε) (𝓝[>] 0) (𝓝 0) := by
    simpa only [id_eq, mul_zero] using ht.const_mul (4 : ℝ)
  have h₃ : Tendsto (fun ε : ℝ => K*(2*ε)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [id_eq, mul_zero] using (ht.const_mul (2 : ℝ)).const_mul K
  have h₄ : f 0 < v := by simpa [f] using h
  exact (h₁.and ((h₂.eventually_lt_const hw).and ((h₃.eventually_lt_const (sub_pos.mpr hy)).and
    (hf.continuousWithinAt.eventually_lt_const h₄)))).exists

/-- Every strict lower target for one finite continuum score holds
eventually on the original lattice at the very same width. -/
theorem StripEntropy.eventually_above_score (h : StripEntropy S b)
    (he : BufferedExterior S C d) (hp : SeparatedStrips S C d) (hm : ExteriorMonotone S)
    (hN : Tendsto N atTop atTop) (hw : 0 < w) (hu : FixedRectangles S J N) (hA : C ≤ A)
    (hq : q ∈ scoreSet J A w) (hζ : ζ < q) :
    ∀ᶠ n in atTop, ζ < N n * stripGap S (N n*w) := by
  obtain ⟨D, W, g, hD, hW, hg, rfl⟩ := hq
  obtain ⟨y, hy, hy'⟩ := exists_between hζ
  rw [blockScore, lt_div_iff₀ (add_pos hW hg), lt_sub_iff_add_lt] at hy'
  let K := 4*C/(w/2)^2
  obtain ⟨ε, hε, hεw, hK, hJ⟩ := score_margin hw hy K hy'
  let u := w - 2*ε
  have h₁ : w/2 ≤ u := by unfold u; linarith only [hεw]
  have h₂ := (half_pos hw).trans_le h₁
  have hu' : u + 2*ε = w := sub_add_cancel _ _
  have hcost : 2*C*(3 + max (D+2*ε) (W+2*ε)/g) ≤
      2*A*(3 + max (D+2*ε) (W+2*ε)/g) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA (by norm_num)) (by positivity)
  have hlow := hu.lower u h₂ D W ε hD hW hε _
    (show y * (W+2*ε+g) + 2*C*(3 + max (D+2*ε) (W+2*ε) / g) < J D W (u+2*ε) from
      (add_le_add_right hcost _).trans_lt (by rwa [hu']))
  filter_upwards [hlow, hN.eventually (eventually_gt_atTop 0),
    (hN.atTop_mul_const hg).eventually (eventually_ge_atTop d),
    (hN.atTop_mul_const (half_pos (half_pos hw))).eventually (eventually_ge_atTop d)]
    with n hlo hn hd hd'
  have hupp := h.scaled_lower hm he hn (by positivity : 0 < D+2*ε)
    (by positivity : 0 < W+2*ε) hg hd h₂
  have hyu : y < N n * stripGap S (N n*u) :=
    lt_of_mul_lt_mul_right ((add_lt_add_iff_right _).mp (hlo.trans_le hupp))
      (by positivity : 0 ≤ W+2*ε+g)
  have hs := h.width_stability he hp hn (half_pos hw) hd' h₁ (half_le_self hw.le)
  rw [show u-w = -(2*ε) by unfold u; ring, abs_neg, abs_of_pos (by positivity : 0 < 2*ε)] at hs
  dsimp only [K] at hK
  linarith only [hyu, (abs_le.mp hs).2, hK]

theorem StripEntropy.score_bound (h : StripEntropy S b)
    (he : BufferedExterior S C d) (hp : SeparatedStrips S C d) (hm : ExteriorMonotone S)
    (hN : Tendsto N atTop atTop) (hw : 0 < w) (hu : FixedRectangles S J N) (hA : C ≤ A)
    (hq : q ∈ scoreSet J A w) : q ≤ C / w := by
  by_contra! hq'
  have ht := h.eventually_above_score he hp hm hN hw hu hA hq hq'
  obtain ⟨n, hn, hn', hd⟩ := (ht.and ((hN.eventually (eventually_gt_atTop 0)).and
    ((hN.atTop_mul_const hw).eventually (eventually_ge_atTop d)))).exists
  have he' := h.gap_le he hp (mul_pos hn' hw) hd
  apply hn.not_ge
  exact (mul_le_mul_of_nonneg_left he' hn'.le).trans_eq (by field_simp)

theorem StripEntropy.score_bounded (h : StripEntropy S b)
    (he : BufferedExterior S C d) (hp : SeparatedStrips S C d) (hm : ExteriorMonotone S)
    (hN : Tendsto N atTop atTop) (hw : 0 < w) (hu : FixedRectangles S J N) (hA : C ≤ A) :
    BddAbove (scoreSet J A w) :=
  ⟨C / w, fun _ hq => h.score_bound he hp hm hN hw hu hA hq⟩

/-- The finite transfer supplies an envelope without an additional
continuum gluing assumption. -/
theorem StripEntropy.score_envelope (h : StripEntropy S b)
    (he : BufferedExterior S C d) (hp : SeparatedStrips S C d) (hm : ExteriorMonotone S)
    (hN : Tendsto N atTop atTop) (hu : FixedRectangles S J N) (hA : C ≤ A) :
    RectangleEnvelope J (scoreRate J A) A := by
  intro D W z g hD hW hz hg
  rw [← sub_le_iff_le_add, ← div_le_iff₀ (add_pos hW hg)]
  exact le_csSup (h.score_bounded he hp hm hN hz hu hA) ⟨D, W, g, hD, hW, hg, rfl⟩

theorem StripEntropy.eventually_above_rate (h : StripEntropy S b)
    (he : BufferedExterior S C d) (hp : SeparatedStrips S C d) (hm : ExteriorMonotone S)
    (hN : Tendsto N atTop atTop) (hw : 0 < w) (hu : FixedRectangles S J N) (hA : C ≤ A)
    (hζ : ζ < scoreRate J A w) :
    ∀ᶠ n in atTop, ζ < N n * stripGap S (N n*w) := by
  obtain ⟨q, hq, hlt⟩ := exists_lt_of_lt_csSup (scoreSet_nonempty J A w) hζ
  exact h.eventually_above_score he hp hm hN hw hu hA hq hlt

end UniqueCFT.Entropy.Sweep
end
