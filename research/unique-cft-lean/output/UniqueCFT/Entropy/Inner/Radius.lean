module

public import UniqueCFT.Entropy.Inner.Loss

/-! Radial control of the omitted part of the cap for each fixed
lattice sample. Only the probe information at the largest tube is used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner

open MeasureTheory Set Filter Metric
open scoped Topology

open Partition

variable {S : Finset Site → ℝ} {P : Set ℂ} {m : ℝ → ℂ → ℝ} {b ε l a R : ℝ}

theorem integrableOn_entryLoss (hb : SiteBound S b) (hP : Window P) (hm : Mask m ε)
    (a l R : ℝ) (ω : Circle × ℂ) (i : Site) :
    IntegrableOn (fun r => entryLoss S P m a r ω i) (Ico l R) := by
  exact Integrable.of_bound
    (measurable_entryLoss S hP hm a measurable_id (measurable_const (a := ω)) i).aestronglyMeasurable
    (2*b) (Eventually.of_forall fun r => by
      rw [Real.norm_eq_abs]; exact entryLoss_abs hb hm P a r ω i)

theorem integrableOn_radialGain (hb : SiteBound S b) (hP : Window P)
    (R U : ℝ) (ω : Circle × ℂ) (i : Site) :
    IntegrableOn (fun s => radialGain S P ω R s i) (Icc 0 U) := by
  exact Integrable.of_bound
    (measurable_radialGain S hP (measurable_const (a := ω)) R measurable_id i).aestronglyMeasurable
    (2*b) (Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs]; exact radialGain_abs hb P ω R s i)

/-- The entry-radius substitution for one fixed site. -/
theorem integral_entryLoss_le (h : Submodular S) (hb : SiteBound S b) (hP : Window P)
    (hd : Disjoint (tube R 0 (a*R)) P) (ha : 0 ≤ a) (hm : Mask m ε) (hε : 0 ≤ ε)
    (l : ℝ) (ω : Circle × ℂ) (i : Site) :
    (∫ r in Ico l R, entryLoss S P m a r ω i) ≤
      ∫ s in Icc 0 (a*R), ε * radialGain S P ω R s i := by
  refine change_le (z := position ω i) (integrableOn_entryLoss hb hP hm _ _ _ _ _)
    ((integrableOn_radialGain hb hP _ _ _ _).const_mul ε) ?_ ?_ ?_
  · intro s hs
    exact mul_nonneg hε (radialGain_nonneg h hP (hd.mono_left (tube_mono le_rfl hs.2 _)) hs.1 ω i)
  · exact fun _ hr hf => entryLoss_support hr.2.le ha hf
  · exact fun _ hr hf => entryLoss_le_radial h hP hd ha hm hr.2 hf

/-- A finite set of sites can be fixed before integrating over the
radius and then over the random translation and rotation. -/
def lossSum (S : Finset Site → ℝ) (P : Set ℂ) (m : ℝ → ℂ → ℝ) (a : ℝ)
    (T : Finset Site) (r : ℝ) (ω : Circle × ℂ) := ∑ i ∈ T, entryLoss S P m a r ω i

theorem integral_lossSum_le (h : Submodular S) (hb : SiteBound S b) (hP : Window P)
    (hd : Disjoint (tube R 0 (a*R)) P) (ha : 0 ≤ a) (hR : 0 ≤ R)
    (hm : Mask m ε) (hε : 0 ≤ ε) (l : ℝ) (T : Finset Site) (ω : Circle × ℂ) :
    (∫ r in Ico l R, lossSum S P m a T r ω) ≤
      ε * (a*R) * sampleInfo S P (tube R 0 (a*R)) ω := by
  have hi (i : Site) (_ : i ∈ T) := integrableOn_entryLoss hb hP hm a l R ω i
  have hj (i : Site) (_ : i ∈ T) :
      IntegrableOn (fun s => ε * radialGain S P ω R s i) (Icc 0 (a*R)) :=
    (integrableOn_radialGain hb hP R _ ω i).const_mul _
  unfold lossSum
  rw [integral_finsetSum _ hi]
  refine (Finset.sum_le_sum (fun i _ => integral_entryLoss_le h hb hP hd ha hm hε l ω i)).trans ?_
  rw [← integral_finsetSum T hj]
  let q := sampleInfo S P (tube R 0 (a*R)) ω
  have he : (∫ _s in Icc 0 (a*R), ε * q) = ε * (a*R) * q := by
    rw [setIntegral_const, Real.volume_real_Icc, sub_zero, max_eq_left (mul_nonneg ha hR), smul_eq_mul]
    ring
  rw [show ε * (a*R) * sampleInfo S P (tube R 0 (a*R)) ω = _ from he.symm]
  refine setIntegral_mono_on (integrable_finsetSum _ hj)
    (integrableOn_const (by simp : volume (Icc (0 : ℝ) (a*R)) ≠ ⊤)) measurableSet_Icc ?_
  intro s hs
  rw [← Finset.mul_sum]
  have hsub := tube_mono (le_refl (0 : ℝ)) hs.2 R
  refine mul_le_mul_of_nonneg_left
    ((radial_sum_le h hP (hd.mono_left hsub) hs.1 ω T).trans ?_) hε
  have hs' := sites_mono (window_tube _ _ _).bounded hsub ω
  have hd' := sites_disjoint hP (window_tube _ _ _) hd.symm ω
  exact h.cmi_mono (Finset.Subset.refl _) hs' hd'

end UniqueCFT.Entropy.Sweep.Inner
end
