module

public import UniqueCFT.Entropy.Isolated.LatticeCap
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Buffered cap cutoffs

In the lattice comparison both windows have the same supporting line.
For the positive continuum reading, moving the larger cap down by the
radius difference identifies its centre with the smaller cap's centre.
The same translation of the positive test fits inside any fixed collar.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Isolated

open Geometry.Pulse Sweep Set Metric
variable {R S L : ℝ} {X Y : Set ℂ}

def down (s : ℝ) (X : Set ℂ) : Set ℂ := (fun z : ℂ => z+(s:ℂ)*Complex.I) ⁻¹' X

theorem down_open (s : ℝ) (hx : IsOpen X) : IsOpen (down s X) :=
  hx.preimage (continuous_id.add continuous_const)

theorem down_nonempty (s : ℝ) (hx : X.Nonempty) : (down s X).Nonempty := by
  obtain ⟨z,hz⟩ := hx
  exact ⟨z-(s:ℂ)*Complex.I,by simpa [down] using hz⟩

theorem down_inside (hy : IsOpen Y) (hb : Bornology.IsBounded X) (hxy : closure X ⊆ Y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s, 0 < s → s < δ → closure (down s X) ⊆ Y := by
  obtain ⟨δ,hδ,ht⟩ := hb.isCompact_closure.exists_thickening_subset_open hy hxy
  refine ⟨δ,hδ,fun s hs hd z hz => ht (mem_thickening_iff.mpr ?_)⟩
  have hc : Continuous (fun z : ℂ => z+(s:ℂ)*Complex.I) := continuous_id.add continuous_const
  refine ⟨z+(s:ℂ)*Complex.I,hc.closure_preimage_subset X hz,?_⟩
  rw [dist_comm,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
  exact hd

theorem cap_nonempty (hR : 0 < R) (hL : 0 < L) : (capWindow (2*R) L).Nonempty := by
  have hp : (0 : ℂ) ∈ tube R 0 L := by
    rw [mem_tube,Complex.zero_im,Complex.zero_re,abs_zero,chord,zero_pow (by decide : 2 ≠ 0),
      sub_zero,Real.sqrt_sq hR.le]
    exact ⟨hR,by linarith,by linarith⟩
  rw [cap_origin]
  exact ⟨(R:ℂ)*Complex.I,by simpa using hp⟩

theorem cap_mono (h : S ≤ R) : capWindow (2*S) L ⊆ capWindow (2*R) L := by
  rintro z ⟨ha,hb,hc,hd⟩
  have hw : capWidth (2*S) z.im ≤ capWidth (2*R) z.im :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) ha.le)
  exact ⟨ha,by linarith only [hb,h],by linarith only [hc,hw],by linarith only [hd,hw]⟩

theorem closure_tube_inside (h : S < R) : closure (tube S 0 L) ⊆ tube R 0 L := by
  have hc : Continuous (fun z : ℂ => chord S z.im) := (continuous_chord S).comp Complex.continuous_im
  have hh : closure (tube S 0 L) ⊆
      {z : ℂ | |z.im| ≤ S ∧ 0 - chord S z.im ≤ z.re ∧ z.re ≤ L + chord S z.im} := by
    apply closure_minimal
    · rintro z ⟨hv,hl,hr⟩
      exact ⟨hv.le,hl.le,hr.le⟩
    · exact (isClosed_le Complex.continuous_im.abs continuous_const).inter
        ((isClosed_le (continuous_const.sub hc) Complex.continuous_re).inter
          (isClosed_le Complex.continuous_re (continuous_const.add hc)))
  intro z hz
  obtain ⟨hv,hl,hr⟩ := hh hz
  have he : z.im^2 ≤ S^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hv _
  have hw : chord S z.im < chord R z.im :=
    Real.sqrt_lt_sqrt (sub_nonneg.mpr he) (by
      have hs := (abs_nonneg _).trans hv
      linarith only [(sq_lt_sq₀ hs (hs.trans h.le)).mpr h])
  exact ⟨hv.trans_lt h,by linarith only [hl,hw],by linarith only [hr,hw]⟩

theorem cap_closure_down (h : S < R) :
    closure (capWindow (2*S) L) ⊆ down (R-S) (capWindow (2*R) L) := by
  rw [cap_origin,cap_origin]
  have hc : Continuous (fun z : ℂ => z-(S:ℂ)*Complex.I) := continuous_id.sub continuous_const
  intro z hz
  change z + (↑(R-S):ℂ)*Complex.I - (R:ℂ)*Complex.I ∈ tube R 0 L
  rw [Complex.ofReal_sub,show z+((R:ℂ)-(S:ℂ))*Complex.I - (R:ℂ)*Complex.I =
    z-(S:ℂ)*Complex.I by ring]
  exact closure_tube_inside h (hc.closure_preimage_subset _ hz)

end UniqueCFT.Entropy.Isolated
end
