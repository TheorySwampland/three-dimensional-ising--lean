module

public import UniqueCFT.Geometry.Roll.Forward
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A disk of affine radius moving on a compact path. At small
arclength the same center of contraction works for all the disks. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll

open Set Metric Real

def drift (c : ℝ → ℂ) (k h : ℝ) : Set ℂ :=
  {z | ∃ s ∈ Icc 0 h, dist z (c s) < 1+k*s}

variable {c : ℝ → ℂ} {d k h κ θ s : ℝ} {z : ℂ}

theorem drift_open (c : ℝ → ℂ) (k h : ℝ) : IsOpen (drift c k h) := by
  have he : drift c k h = ⋃ s ∈ Icc 0 h, ball (c s) (1+k*s) := by
    ext z
    simp [drift]
  rw [he]
  exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball

theorem drift_witness (hc : Continuous c) (hz : z ∈ closure (drift c k h)) :
    ∃ s ∈ Icc 0 h, dist z (c s) ≤ 1+k*s := by
  let I := Icc 0 h
  let A := {u : ℂ × I | dist u.1 (c u.2) ≤ 1+k*u.2}
  have hs : IsClosed A := isClosed_le (continuous_fst.dist (hc.comp
    (continuous_subtypeVal.comp continuous_snd))) (by fun_prop)
  have hi : drift c k h ⊆ Prod.fst '' A := by
    rintro y ⟨s,h₀,hy⟩
    exact ⟨(y,⟨s,h₀⟩),hy.le,rfl⟩
  have : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨⟨_,t⟩,ht,rfl⟩ := closure_minimal hi (isClosedMap_fst_of_compactSpace _ hs) hz
  exact ⟨t,t.property,ht⟩

theorem drift_contract (hc : Continuous c)
    (h₀ : ∀ t ∈ Icc 0 h, ‖c t‖ < 1+k*t) (hs : s ∈ Ioo 0 1)
    (hz : z ∈ closure (drift c k h)) : s • z ∈ drift c k h := by
  obtain ⟨t,ht,he⟩ := drift_witness hc hz
  refine ⟨t,ht,?_⟩
  rw [dist_eq_norm,show s • z - c t = s • (z - c t) - (1-s) • c t by
    rw [smul_sub,sub_smul,one_smul,sub_sub_sub_cancel_right]]
  refine (norm_sub_le _ _).trans_lt ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hs.1,
    abs_of_pos (sub_pos.mpr hs.2),← dist_eq_norm]
  linarith only [mul_le_mul_of_nonneg_left he hs.1.le,
    mul_lt_mul_of_pos_left (h₀ t ht) (sub_pos.mpr hs.2)]

theorem drift_linear (κ h : ℝ) : linearSweep κ h = drift Complex.ofReal (-κ) h := by
  simp only [linearSweep,drift,neg_mul,sub_eq_add_neg]

theorem drift_front (d k h : ℝ) :
    frontSweep d k h = drift (fun s => center d (-(s/d))) k h := rfl

theorem drift_rear (hd : 0 < d) (θ : ℝ) :
    sweep d θ = drift (fun s => center d (s/d)) 0 (d*θ) := by
  ext z
  constructor
  · rintro ⟨t,ht,he⟩
    refine ⟨d*t,⟨mul_nonneg hd.le ht.1,mul_le_mul_of_nonneg_left ht.2 hd.le⟩,?_⟩
    simpa only [mul_div_cancel_left₀ _ hd.ne',zero_mul,add_zero] using he
  rintro ⟨t,ht,he⟩
  refine ⟨t/d,⟨div_nonneg ht.1 hd.le,(div_le_iff₀ hd).mpr
    (by rw [mul_comm]; exact ht.2)⟩,?_⟩
  simpa only [zero_mul,add_zero] using he

theorem front_contract (hd : 0 < d) (hk : 0 ≤ k) (hh : h < 1) (hs : s ∈ Ioo 0 1)
    (hz : z ∈ closure (frontSweep d k h)) : s • z ∈ frontSweep d k h := by
  apply drift_contract (c := fun t => center d (-(t/d)))
    ((continuous_center d).comp (by fun_prop)) _ hs hz
  exact fun _ ht => (center_le_arc hd ht.1).trans_lt (ht.2.trans_lt
    (hh.trans_le (le_add_of_nonneg_right (mul_nonneg hk ht.1))))

theorem linear_contract (hκ : κ ≤ 1) (hh : h < 1/2) (hs : s ∈ Ioo 0 1)
    (hz : z ∈ closure (linearSweep κ h)) : s • z ∈ linearSweep κ h := by
  rw [drift_linear] at hz ⊢
  refine drift_contract Complex.continuous_ofReal ?_ hs hz
  intro t ht
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
  linarith only [ht.2,hh,mul_le_mul_of_nonneg_right hκ ht.1]

end UniqueCFT.Geometry.Roll
end
