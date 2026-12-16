module

public import UniqueCFT.Entropy.Strip.Lower.Exhaustion
import Mathlib.Tactic.Linarith

/-! Lower strip rates in windows of fixed finite depth. A prescribed
endpoint loss can be chosen after the recovery depth, so the result
also applies to rows with arbitrarily large fixed margins. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Short

open Filter Sweep

def LongStrip (J : ℝ → ℝ → ℝ → ℝ) (w z : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ D L₀ : ℝ, 0 < D ∧ 0 < L₀ ∧
    ∀ L : ℝ, L₀ ≤ L → (z-ε)*L ≤ J D L w

variable {J : ℝ → ℝ → ℝ → ℝ} {w z : ℝ}

theorem LongStrip.margin (h : LongStrip J w z) (ε : ℝ) (he : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ M : ℝ, 0 < M →
      ∀ᶠ L : ℝ in atTop, (z-ε)*L ≤ J D (L-2*M) w := by
  obtain ⟨D,L₀,hD,_,hL⟩ := h _ (half_pos he)
  refine ⟨D,hD,fun M _ => ?_⟩
  filter_upwards [eventually_ge_atTop (L₀+2*M),
    eventually_ge_atTop ((z-ε/2)*(2*M)/(ε/2))] with L h₁ h₂
  apply le_trans _ (hL _ (by linarith only [h₁] : L₀ ≤ L-2*M))
  linarith only [(div_le_iff₀ (half_pos he)).mp h₂]

theorem longStrip_of_canonical {S : Finset Site → ℝ} {b C d : ℝ} {N : ℕ → ℝ}
    (h : StripEntropy S b) (he : BufferedExterior S C d) (hp : SeparatedStrips S C d)
    (hc : StripPartition S C d) (hm : ExteriorMonotone S) (hC : 0 ≤ C)
    (hN : Tendsto N atTop atTop) (hw : 0 < w) (hu : FixedRectangles S J N) :
    LongStrip J w (canonicalRate J w) := by
  intro ε hε
  obtain ⟨D,hD,hL⟩ := h.eventually_rectangle_lower he hp hc hm hC hN hw hu
    (sub_lt_self _ hε)
  obtain ⟨B,hB⟩ := eventually_atTop.mp hL
  refine ⟨D,max 1 B,hD,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro L h₁
  have hl : 0 < L := zero_lt_one.trans_le ((le_max_left _ _).trans h₁)
  exact ((lt_div_iff₀ hl).mp (hB L ((le_max_right _ _).trans h₁) D le_rfl)).le

end UniqueCFT.Entropy.Pulse.Short
end
