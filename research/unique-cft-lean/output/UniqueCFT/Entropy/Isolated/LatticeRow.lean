module

public import UniqueCFT.Entropy.Isolated.LatticeWindow
public import UniqueCFT.Entropy.Isolated.StripBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A horizontal row on the sampled plane

The second window need not be another cap. A bounded window in the
open half-plane, avoiding the previous marks, fits into a long rectangle
whose extra length and height do not depend on the number of periods.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Isolated

open Geometry.Pulse Sweep Set

variable {X B : Set ℂ} {R L m d e D H : ℝ} {n i j : ℕ}

theorem row_margin (hL : 0 < L) (hij : i < j) : (i:ℝ)*L + L ≤ j*L := by
  rw [← add_one_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hL.le

theorem row_disjoint (hL : 0 < L) (hm : 0 < m) (hd : m ≤ d) (hR : 0 < R)
    (hs : 2*R*e < m^2) (hx : X ⊆ slice L m d e) (hij : i ≠ j) :
    Disjoint (atX (i*L) X) (atX (j*L) (capWindow (2*R) L)) := by
  apply Disjoint.mono_left (atX_mono _ hx)
  rcases lt_or_gt_of_ne hij with h|h
  · exact slice_left_disjoint hm hd hR hs (row_margin hL h)
  · exact slice_right_disjoint hm hR hs (row_margin hL h)

theorem row_previous (hL : 0 < L) (hx : X ⊆ slice L m d e)
    (hd : Disjoint (prior d e) B) (hij : i < j) :
    Disjoint (atX (i*L) X) (atX (j*L) B) := by
  have hh := (atX_mono (i*L) hx).trans (previous_slice (row_margin hL hij))
  exact disjoint_left.mpr fun _ hz hw => disjoint_left.mp hd (hh hz) hw

theorem row_shallow (hL : 0 < L) (hm : 0 < m) (hd : m ≤ d)
    (hx : X ⊆ slice L m d e) (n : ℕ) :
    series (fun i : ℕ => atX (i*L) X) n ⊆ shallowBand e 0 (n*L) := by
  intro z hz
  obtain ⟨i,hi,hz⟩ := mem_series.mp hz
  obtain ⟨ha,hb,hc,hw⟩ := atX_slice.mp (atX_mono _ hx hz)
  exact ⟨by linarith only [ha,hm,show (0:ℝ) ≤ i*L by positivity],
    by linarith only [hb,hm,hd,row_margin hL hi],hc,hw.le⟩

theorem band_in_cap (R L : ℝ) : band (2*R) 0 L ⊆ capWindow (2*R) L := by
  rintro z ⟨hx,hy,hu,hv⟩
  have hw : 0 ≤ capWidth (2*R) z.im := Real.sqrt_nonneg _
  exact ⟨hu,hv,by linarith only [hw,hx],by linarith only [hw,hy]⟩

theorem exists_row_box (R : ℝ) (hb : Window B) (hu : B ⊆ above 0) :
    ∃ D H : ℝ, 0 ≤ D ∧ 2*R ≤ H ∧ B ⊆ band H (-D) D := by
  obtain ⟨K,hK⟩ := hb.bounded.exists_norm_le
  let D := |K|+1
  have hk : K < D := (le_abs_self K).trans_lt (lt_add_one _)
  refine ⟨D,max D (2*R),by unfold D; positivity,le_max_right _ _,?_⟩
  intro z hz
  have h := (hK z hz).trans_lt hk
  have hh := abs_lt.mp ((Complex.abs_re_le_norm z).trans_lt h)
  exact ⟨hh.1,hh.2,hu hz,((le_abs_self _).trans (Complex.abs_im_le_norm z)).trans_lt
    (h.trans_le (le_max_left _ _))⟩

theorem row_in_box (hL : 0 < L) (hb : B ⊆ band H (-D) D) (hi : i < n) :
    atX (i*L) B ⊆ band H (-D) (n*L + D) := by
  intro z hz
  have hh := hb hz
  simp only [band,mem_ofPred_eq,Complex.sub_re,Complex.ofReal_re,Complex.sub_im,
    Complex.ofReal_im,sub_zero] at hh
  exact ⟨by linarith only [hh.1,show (0:ℝ) ≤ i*L by positivity],
    by linarith only [hh.2.1,row_margin hL hi,hL],hh.2.2⟩

end UniqueCFT.Entropy.Isolated
end
