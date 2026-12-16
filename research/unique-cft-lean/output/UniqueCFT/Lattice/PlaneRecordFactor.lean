module

public import UniqueCFT.Lattice.PlaneRecordPatch
import Mathlib.Tactic.Ring

/-! The two-copy correction for a measured window is the geometric
mean of the inverse likelihoods with the enlarged conditioning rings.
The sites updated in each copy are unchanged. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Buffer

open Entropy QFTModel.Ising3D

set_option synthInstance.maxSize 1024

variable {p : Pair} {L R : Finset PlaneSite}
    (b : Buffer p) (s : Patch (b.volume \ p.first)) (t : Patch (b.volume \ p.second))
    (ν : CriticalState) (hl : L ⊆ p.first) (hr : R ⊆ p.second)

theorem first_subset : p.first ⊆ b.volume := Finset.subset_union_left.trans b.contain
theorem second_subset : p.second ⊆ b.volume := Finset.subset_union_right.trans b.contain

def labelPatchProb (d : (s.Fixed × t.Fixed) × (Pattern L × Pattern R))
    (i : Pattern s.sites × Pattern t.sites) : ℝ :=
  s.labelProb ν hl d.1.1 d.2.1 i.1 * t.labelProb ν hr d.1.2 d.2.2 i.2

theorem labelPatchProb_pos (d : (s.Fixed × t.Fixed) × (Pattern L × Pattern R))
    (i : Pattern s.sites × Pattern t.sites) : 0 < b.labelPatchProb s t ν hl hr d i :=
  mul_pos (s.labelProb_pos _ _ _ _ _) (t.labelProb_pos _ _ _ _ _)

theorem sum_labelPatchProb (d : (s.Fixed × t.Fixed) × (Pattern L × Pattern R)) :
    ∑ i, b.labelPatchProb s t ν hl hr d i = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [labelPatchProb, ← Finset.mul_sum, Patch.sum_labelProb, mul_one]

/-- The observable scalar correction on the two original plane samples. -/
def labelRatio (x y : PlaneSite → Bool) :=
  Real.sqrt (((s.withLabel b.first_subset hl).ratio ν x)⁻¹ *
    ((t.withLabel b.second_subset hr).ratio ν y)⁻¹)

private theorem labelCorrection_sq (x y : PlaneSite → Bool) :
    Update.correction (b.separatePatch s t)
      (fun d => b.labelPatchProb s t ν hl hr (d,readPattern L x,readPattern R y)) (b.chart ν)
      (readPattern b.volume x) (readPattern b.volume y) ^ 2 =
      ((s.withLabel b.first_subset hl).ratio ν x)⁻¹ *
        ((t.withLabel b.second_subset hr).ratio ν y)⁻¹ := by
  simp only [Update.correction, div_pow, mul_pow, Update.root, Update.scale_sq,
    Real.sq_sqrt (b.labelPatchProb_pos s t ν hl hr _ _).le, retained_mass_read, vacuum_mass,
    separatePatch_read, Patch.inv_ratio_withLabel, div_mul_div_comm]
  simp only [labelPatchProb]
  ring

theorem labelCorrection_read {S : Type*}
    (k : Pattern p.first × Pattern p.second ≃ S × (Pattern L × Pattern R))
    (hk : ∀ x y, (k (readPattern p.first x, readPattern p.second y)).2 =
      (readPattern L x,readPattern R y)) (x y : PlaneSite → Bool) :
    Update.correction (Update.retainLabel (b.separatePatch s t) (Pattern L × Pattern R))
      (b.labelPatchProb s t ν hl hr) (Update.labelChart k (b.chart ν))
      (readPattern b.volume x) (readPattern b.volume y) = b.labelRatio s t ν hl hr x y := by
  rw [Update.label_correction, windows_read, hk, labelRatio, ← b.labelCorrection_sq s t ν hl hr]
  exact (Real.sqrt_sq (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (b.vacuum_pos ν _ _).le)).symm

end UniqueCFT.StripWindow.Buffer
end
