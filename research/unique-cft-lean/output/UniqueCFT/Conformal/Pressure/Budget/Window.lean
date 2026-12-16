module

public import UniqueCFT.Conformal.Pressure.Budget.Plate
public import UniqueCFT.Geometry.Pulse.Short.Separation
public import UniqueCFT.Geometry.Pulse.NotchBox
public import UniqueCFT.Geometry.Pulse.FlatChannel

/-! The half-plane with a centered rectangular opening. Its size is
a constant fraction of the common clearance in the moving frame. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Budget

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short Set

def W (ρ : ℝ) := Short.platformDepth 128 * ρ / 4

def opening (w : ℝ) := rectangle (-w) w w

def rest (w : ℝ) := region 0 ∩ develop (closure (opening w))ᶜ

def remainder (w : ℝ) := above 0 \ closure (opening w)

theorem W_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < W ρ :=
  div_pos (mul_pos (Short.depth_pos (by norm_num)) hρ) (by norm_num)

theorem W_depth (ρ : ℝ) : 4 * W ρ = Short.platformDepth 128 * ρ := by
  unfold W
  ring

theorem rest_open (w : ℝ) : IsOpen (rest w) :=
  (isOpen_region _).inter (isOpen_develop isClosed_closure.isOpen_compl)

theorem opening_open (w : ℝ) : IsOpen (opening w) := open_rectangle _ _ _

theorem remainder_open (w : ℝ) : IsOpen (remainder w) :=
  (show IsOpen (above 0) from isOpen_lt continuous_const Complex.continuous_im).sdiff
    isClosed_closure

theorem rest_develop (w : ℝ) : rest w = develop (remainder w) := by
  have ha : develop (above 0) = region 0 := (develop_above_plane 0).trans (region_const 0).symm
  rw [remainder,sdiff_eq,develop_inter,ha]
  rfl

theorem rest_antitone : Antitone rest := by
  intro u w huw
  refine inter_subset_inter_right _ (develop_mono (compl_subset_compl.mpr (closure_mono ?_)))
  rintro z ⟨⟨h₁,h₂⟩,h₃,h₄⟩
  exact ⟨⟨(neg_le_neg huw).trans_lt h₁,h₂.trans_le huw⟩,h₃,h₄.trans_le huw⟩

theorem opening_closure {w : ℝ} (hw : 0 < w) :
    closure (opening w) = {z | |z.re| ≤ w ∧ z.im ∈ Icc 0 w} := by
  rw [opening,closure_rectangle (neg_lt_self hw) hw]
  ext z
  exact and_congr (abs_le.symm) Iff.rfl

theorem rest_rectangle {w : ℝ} (hw : 0 < w) {z : ℂ} :
    z ∈ remainder w ↔ 0 < z.im ∧ (w < |z.re| ∨ w < z.im) := by
  rw [remainder,opening_closure hw]
  simp only [above,mem_sdiff,mem_ofPred_eq,mem_Icc]
  constructor
  · rintro ⟨h,k⟩
    exact ⟨h,or_iff_not_imp_left.mpr (fun hu => lt_of_not_ge fun hv =>
      k ⟨le_of_not_gt hu,h.le,hv⟩)⟩
  · rintro ⟨h,k⟩
    exact ⟨h,fun hf => k.elim (not_lt.mpr hf.1) (not_lt.mpr hf.2.2)⟩

end UniqueCFT.Entropy.Pressure.Budget
end
