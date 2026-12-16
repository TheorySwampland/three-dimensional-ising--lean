module

public import UniqueCFT.Lattice.Report.Arc.Taper
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A difference of order d on a three-dimensional annulus tests
a reading of order little-o of the complementary power. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Rigidity.Profile Filter Real
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le box_card_cast)
open scoped Topology

def BandDecay (n m : ℕ) (f : Site → ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∀ᶠ j : ℕ in atTop, ∀ z : Site,
    (n:ℝ)^j/2 ≤ ‖realPoint z‖ → ‖realPoint z‖ ≤ 4*(n:ℝ)^j →
      ((n:ℝ)^j)^m * |f z| ≤ ε

def BandWeight (n d : ℕ) (w : ℕ → Site →₀ ℝ) : Prop :=
  ∃ C > (0:ℝ), ∀ᶠ j : ℕ in atTop, ∀ z ∈ (w j).support,
    (n:ℝ)^j/2 ≤ ‖realPoint z‖ ∧ ‖realPoint z‖ ≤ 4*(n:ℝ)^j ∧
      ((n:ℝ)^j)^d * |w j z| ≤ C

variable {n d m : ℕ} {w : ℕ → Site →₀ ℝ} {f : Site → ℝ}

theorem BandWeight.test (hw : BandWeight n d w) (hn : 2 ≤ n)
    (hm : d+m = 3) (hf : BandDecay n m f) :
    Tendsto (fun j => weigh (w j) f) atTop (𝓝 0) := by
  obtain ⟨C,hC,hW⟩ := hw
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/(730*C)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [hW,hf δ hδ,scale_large hn 1] with j hj hf' hj'
  let r := (n:ℝ)^j
  have hr : 0 < r := scale_pos hn j
  have hb : (w j).support ⊆ box (4*n^j) := by
    intro z hz
    have h := (hj z hz).2.1
    rw [real_norm] at h
    exact mem_box_iff_latticeRadius_le.mpr ((Nat.cast_le (α := ℝ)).mp (by push_cast; exact h))
  have hc : ((w j).support.card:ℝ) ≤ 729*r^3 := by
    refine (Nat.cast_le.mpr (Finset.card_le_card hb)).trans ?_
    rw [show ((box (4*n^j)).card:ℝ) = (2*((4*n^j:ℕ):ℝ)+1)^3 from box_card_cast _]
    push_cast
    have ht : 2*(4*r)+1 ≤ 9*r := by change 1 ≤ r at hj'; linarith only [hj']
    exact (pow_le_pow_left₀ (by positivity) ht 3).trans_eq (by ring)
  have hi (z : Site) (hz : z ∈ (w j).support) :
      r^3 * |w j z • f z| ≤ C*δ := by
    obtain ⟨ha,hb,hu⟩ := hj z hz
    have ht := hf' z ha hb
    rw [smul_eq_mul,abs_mul,← hm,pow_add,mul_mul_mul_comm]
    exact mul_le_mul hu ht (by positivity) hC.le
  rw [Real.dist_eq,sub_zero]
  apply lt_of_mul_lt_mul_left _ (pow_pos hr 3).le
  calc
    r^3 * |weigh (w j) f| ≤ r^3 * ∑ z ∈ (w j).support, |w j z • f z| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ ∑ _ ∈ (w j).support, C*δ := by rw [Finset.mul_sum]; exact Finset.sum_le_sum hi
    _ ≤ 729*r^3*(C*δ) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ < r^3*ε := by
      unfold δ
      field_simp
      norm_num

end UniqueCFT.Report.Arc
end
