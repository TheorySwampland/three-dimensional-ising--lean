module

public import UniqueCFT.Entropy.Strip.Rate
public import UniqueCFT.Entropy.Partition.Average
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One finite rectangle bounds the infinite strip rate

The number of periods tends to infinity at fixed lattice spacing.
Taking a square aspect ratio m² then leaves an error O(1/(θ m w)).
No moving-geometry transfer to a continuum net is used here.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Filter Set
open scoped Topology

variable {S : Finset Site → ℝ} {b C d w G L u m θ : ℝ}

theorem StripEntropy.gap_le_depth (h : StripEntropy S b) (he : BufferedExterior S C d)
    (hp : SeparatedStrips S C d) (hw : 0 < w) (hG : 0 < G) (hd : d ≤ G) :
    stripGap S w ≤ depthRate S G w + 2 * (C/G) := by
  have h₁ := h.gap_le he hp hG hd
  have h₂ := stripGap_nonneg (h.bddAbove he) (show 0 < 2*G+w by positivity)
  unfold stripGap at *
  unfold depthRate
  linarith only [h₁, h₂]

theorem StripEntropy.depth_le_partition (h : StripEntropy S b) (hp : StripPartition S C d)
    (hu : 0 < u) (hd : d ≤ u) (hw : 8*u ≤ w) (hG : w ≤ G) (hL : 8*G ≤ L) :
    depthRate S G w ≤
      stripMI S (G+2*u) (L+G+2*u) (w-2*u) / L + 16*C*(1+G/u+L/G)/L := by
  have hw' : 0 < w := by linarith
  have hG' : 0 < G := hw'.trans_le hG
  have hL' : 0 < L := by linarith
  have htop : Tendsto (fun n : ℕ => (n:ℝ)*L) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hL'
  apply le_of_tendsto ((h.tendsto_base hG'.le hw'.le).comp htop)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hnL := mul_pos hn' hL'
  have hi := (h.base_le hG'.le hw'.le hnL.le).trans (hp n L G w u hu hd hw hG hL)
  change stripBase S G (n*L) w / (n*L) ≤ _
  apply (div_le_iff₀ hnL).mpr
  apply hi.trans
  exact le_of_eq (by field_simp)

private theorem scaled_cost (hC : 0 ≤ C) (hw : 0 < w) (hm : 8 ≤ m)
    (ht : 0 < θ) (ht' : 8*θ ≤ 1) :
    16*C*(1+(m*w)/(θ*w)+(m^2*w)/(m*w))/(m^2*w) + 2*(C/(m*w)) ≤
      50*C/(m*θ*w) := by
  have hm' : 0 < m := by linarith
  have h₁ : θ ≤ m := by linarith
  have h₂ : θ*m ≤ m := mul_le_of_le_one_left hm'.le (by linarith)
  have h₃ : 16*(θ + m + θ*m) + 2*(θ*m) ≤ 50*m := by linarith
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h₃ hC]

/-- A one-sided estimate using a single rectangle with a positive gap.
The variables G, L and u have been chosen as mw, m²w and θw. -/
theorem StripEntropy.gap_upper (h : StripEntropy S b)
    (he : BufferedExterior S C d) (hp : SeparatedStrips S C d) (hc : StripPartition S C d)
    (hC : 0 ≤ C) (hw : 0 < w) (hm : 8 ≤ m)
    (ht : 0 < θ) (ht' : 8*θ ≤ 1) (hd : d ≤ θ*w) :
    stripGap S w ≤
      stripMI S ((m+2*θ)*w) ((m^2+m+2*θ)*w) ((1-2*θ)*w) / (m^2*w) +
      50*C/(m*θ*w) := by
  have hG : w ≤ m*w := le_mul_of_one_le_left hw.le (by linarith)
  have ht₁ : 8*(θ*w) ≤ w := by
    rw [← mul_assoc]
    exact mul_le_of_le_one_left hw.le ht'
  have hL : 8*(m*w) ≤ m^2*w := by
    rw [← mul_assoc, sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (by linarith)) hw.le
  have hg := h.gap_le_depth he hp hw (hw.trans_le hG)
    (hd.trans ((show θ*w ≤ w by linarith [mul_pos ht hw]).trans hG))
  have hu := h.depth_le_partition hc (mul_pos ht hw) hd ht₁ hG hL
  rw [show m*w+2*(θ*w) = (m+2*θ)*w by ring,
    show m^2*w+m*w+2*(θ*w) = (m^2+m+2*θ)*w by ring,
    show w-2*(θ*w) = (1-2*θ)*w by ring] at hu
  linarith only [hg, hu, scaled_cost hC hw hm ht ht']

end UniqueCFT.Entropy.Sweep
end
