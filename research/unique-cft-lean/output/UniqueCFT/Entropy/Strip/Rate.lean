module

public import UniqueCFT.Entropy.Strip.Ceiling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounds for the information rate across a strip

First send the length to infinity at fixed depth. The limit of the three
rectangle terms exists by submodularity. Positivity of exterior information
bounds these terms by the mutual information of two separated rectangles.
The depth limit then gives the inverse-width upper bound.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Set Filter MeasureTheory
open scoped Topology

variable {S : Finset Site → ℝ} {b D L w C d : ℝ}

/-- Basic entropy laws used by the strip argument. -/
structure StripEntropy (S : Finset Site → ℝ) (b : ℝ) : Prop where
  submod : Submodular S
  translate : TranslationInvariant S
  nonneg : ∀ s, 0 ≤ S s
  site : SiteBound S b
  empty : S ∅ = 0
  triangle : ∀ A B, A ⊆ B → S (B \ A) ≤ S A + S B

/-- This separation estimate only concerns bounded pairs of rectangles. -/
def SeparatedStrips (S : Finset Site → ℝ) (C d : ℝ) : Prop :=
  ∀ D w L : ℝ, d ≤ w → w ≤ D → D ≤ L → stripMI S D L w ≤ C * (1 + L / w)

theorem StripEntropy.exterior_nonneg (h : StripEntropy S b)
    {A K : Set ℂ} (ha : Window A) (hk : Window K) (hsub : A ⊆ K) :
    0 ≤ exteriorCost S A K := by
  have h₁ := integrable_sites S ha
  have h₂ := integrable_sites S hk
  rw [exteriorCost, sub_nonneg, average, average, average, ← integral_add h₁ h₂]
  refine integral_mono (integrable_sites S (hk.sdiff ha)) (h₁.add h₂) ?_
  intro ω
  dsimp only
  rw [sites_sdiff hk.bounded ha.bounded]
  exact h.triangle _ _ (sites_mono hk.bounded hsub ω)

theorem StripEntropy.bddAbove (h : StripEntropy S b) (he : BufferedExterior S C d) :
    BddAbove (stripRate S '' Ioi 0) :=
  he.rate_bddAbove h.submod h.translate h.nonneg h.site h.empty

theorem StripEntropy.monotone (h : StripEntropy S b) : MonotoneOn (stripRate S) (Ioi 0) :=
  stripRate_monotone h.submod h.translate h.nonneg h.site

theorem StripEntropy.tendsto_rate (h : StripEntropy S b) (hw : 0 ≤ w) :
    Tendsto (fun l => stripCost S w l / l) atTop (𝓝 (stripRate S w)) :=
  tendsto_stripRate h.submod h.translate h.nonneg h.site hw

/-- The finite-length expression after removing the exterior term. -/
def stripBase (S : Finset Site → ℝ) (D L w : ℝ) : ℝ :=
  2 * stripCost S D L - stripCost S (2*D+w) L - stripCost S w L

/-- The same expression after taking the length limit. -/
def depthRate (S : Finset Site → ℝ) (D w : ℝ) : ℝ :=
  2 * stripRate S D - stripRate S (2*D+w) - stripRate S w

theorem StripEntropy.tendsto_base (h : StripEntropy S b) (hD : 0 ≤ D) (hw : 0 ≤ w) :
    Tendsto (fun L => stripBase S D L w / L) atTop (𝓝 (depthRate S D w)) := by
  simpa only [stripBase, depthRate, sub_div, mul_div_assoc] using
    (((h.tendsto_rate hD).const_mul 2).sub
      (h.tendsto_rate (show 0 ≤ 2*D+w by linarith))).sub (h.tendsto_rate hw)

theorem StripEntropy.base_le (h : StripEntropy S b) (hD : 0 ≤ D) (hw : 0 ≤ w) (hL : 0 ≤ L) :
    stripBase S D L w ≤ stripMI S D L w := by
  rw [stripMI_decomposition h.translate h.site hD hw hL]
  exact le_add_of_nonneg_right (h.exterior_nonneg (window_band _ _ _) (window_band _ _ _)
    (gap_in_band hD _ _))

theorem tendsto_affine_div (x y : ℝ) :
    Tendsto (fun l : ℝ => (x*l + y) / l) atTop (𝓝 x) := by
  have ht : Tendsto (fun l : ℝ => y/l) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  simpa only [add_zero] using (ht.const_add x).congr' (f₂ := fun l => (x*l+y)/l) (by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with l hl
    rw [add_div, mul_div_cancel_right₀ _ hl.ne'])

theorem StripEntropy.depthRate_le (h : StripEntropy S b) (hp : SeparatedStrips S C d)
    (hw : 0 < w) (hd : d ≤ w) (hD : w ≤ D) : depthRate S D w ≤ C/w := by
  have hD' := hw.le.trans hD
  apply le_of_tendsto_of_tendsto (h.tendsto_base hD' hw.le) (tendsto_affine_div (C/w) C)
  filter_upwards [eventually_ge_atTop D] with L hL
  apply div_le_div_of_nonneg_right _ (hD'.trans hL)
  apply ((h.base_le hD' hw.le (hD'.trans hL)).trans (hp D w L hd hD hL)).trans
  exact le_of_eq (by field_simp; ring)

theorem StripEntropy.tendsto_depthRate (h : StripEntropy S b)
    (he : BufferedExterior S C d) (w : ℝ) :
    Tendsto (fun D => depthRate S D w) atTop (𝓝 (stripGap S w)) := by
  have ht := tendsto_stripCeiling h.monotone (h.bddAbove he)
  have hu : Tendsto (fun D : ℝ => 2*D+w) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ tendsto_id
    filter_upwards [eventually_ge_atTop (-w)] with D hD
    change D ≤ 2*D+w
    linarith
  have hh := ((ht.const_mul 2).sub (ht.comp hu)).sub_const (stripRate S w)
  rw [show 2 * stripCeiling S - stripCeiling S = stripCeiling S by ring] at hh
  exact hh

/-- The depth limit does not assume the existence of a limiting field. -/
theorem StripEntropy.gap_le (h : StripEntropy S b) (he : BufferedExterior S C d)
    (hp : SeparatedStrips S C d) (hw : 0 < w) (hd : d ≤ w) : stripGap S w ≤ C/w := by
  apply le_of_tendsto (h.tendsto_depthRate he w)
  filter_upwards [eventually_ge_atTop w] with D hD
  exact h.depthRate_le hp hw hd hD

end UniqueCFT.Entropy.Sweep
end
