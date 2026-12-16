module

public import UniqueCFT.Entropy.Repair.Join.Payment
public import UniqueCFT.Entropy.Repair.Join.Pressure
public import UniqueCFT.Entropy.Loop.Splice.Slice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The same sweep pays for each of the six internal wings and the
exit, with the normal component multiplied by the repair aperture. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair.Join.Link

open Sweep Anchor Bend Set MeasureTheory

variable {j : Link} {N a β c ρ s y : ℝ} {g : Bend} {S : Finset Site → ℝ} {M : ℝ}

private theorem absorb {P E u : ℝ} (hb : 0 < β) (hc : 0 ≤ c) (hu : u ≤ 12)
    (ha : 0 ≤ a) (he : a ≤ 4*c*β) (hp : 0 ≤ P) (hv : P*β^2 ≤ 128*E) :
    a * (u * P) ≤ 6144*c/β * E := by
  rw [div_mul_eq_mul_div,le_div_iff₀ hb]
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu ha) (mul_nonneg hp hb.le)
  have hi := mul_le_mul_of_nonneg_right he (mul_nonneg hp hb.le)
  linarith only [hh,hi,mul_le_mul_of_nonneg_left hv hc]

theorem Trapped.pointwise (hj : j.Trapped a β) (hs : Submodular S) (hm : SiteBound S M)
    (hn : 0 < N) (ht : g.T = N*j.total s) (hg : g.Opening β)
    (hd : g.Reserve ρ) (hρ : ρ ≤ g.T/128) (ha : 0 ≤ a)
    (hc : 0 ≤ c) (he : a ≤ 4*c*β) (h₁ : s ∈ Icc (1/2:ℝ) 6)
    (hy : y ∈ Ioo (j.total s/8) (7*j.total s/8)) :
    j.payment S N a β (s,y) ≤ 6144*c/β * g.payload ρ S N β y := by
  have hu := j.total_range h₁
  have hy' : 0 < y := by linarith only [hy.1,hu.1]
  by_cases hz : (s,y) ∈ range
  · obtain ⟨hR,hr,h₁,h₂,h₃,h₄⟩ := j.physical hz
    have hi := scaled_full hn ht hy
    have hh := hj.cost_le hs hm hn hR hr h₁ h₂ (by rw [h₃]; exact ht) hg
      (by rw [h₄]; exact hi) hd hρ ha
    rw [payment,indicator_of_mem hz]
    refine hh.trans ?_
    rw [h₃,h₄]
    exact absorb hg.positive hc hu.2 ha he (mul_nonneg (mul_nonneg (sq_nonneg N) hy'.le)
      (integral_nonneg fun _ => hd.nonneg hs hm _)) (Splice.charged hg hd hs hm N hy')
  rw [payment,indicator_of_notMem hz]
  exact mul_nonneg (div_nonneg (by positivity) hg.positive.le) (Splice.payload_nonneg hd hs hm N β hy')

theorem Trapped.slice_le (hj : j.Trapped a β) (hs : StripEntropy S M) (hext : ExteriorDecay S)
    (hn : 0 < N) (ht : g.T = N*j.total s) (hg : g.Opening β)
    (hd : g.Reserve ρ) (hρ : ρ ≤ g.T/128) (ha : 0 ≤ a)
    (hc : 0 ≤ c) (he : a ≤ 4*c*β) (h₁ : s ∈ Icc (1/2:ℝ) 6) :
    j.slice S N a β s ≤ 6144*c/β *
      exchange S g.active (g.filled ρ) (g.flip (g.filled ρ)) := by
  obtain ⟨hi,hv⟩ := hg.payload_full hd hn ht hs.submod hs.translate hs.site hext
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (div_nonneg (by positivity) hg.positive.le))
  rw [slice_eq,←integral_const_mul]
  exact integral_mono_of_nonneg (.of_forall fun _ => j.payment_nonneg _ _ ha _ _)
    (hi.const_mul _) ((ae_restrict_mem measurableSet_Ioo).mono fun _ hy =>
      hj.pointwise hs.submod hs.site hn ht hg hd hρ ha hc he h₁ hy)

end UniqueCFT.Entropy.Repair.Join.Link
end
