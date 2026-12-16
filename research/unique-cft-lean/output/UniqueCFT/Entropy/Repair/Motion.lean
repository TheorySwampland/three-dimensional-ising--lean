module

public import UniqueCFT.Entropy.Loop.ForceFinite
public import UniqueCFT.Entropy.Inner.Reflection
public import UniqueCFT.Entropy.SweepContinuity
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Isometries of the two-sided pressure. Rigid motions require no
symmetry of the lattice. A reflection uses horizontal flip invariance
of the entropy; the lattice truncation is reindexed before taking the
infimum. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.TwoSided

open MeasureTheory Set Filter Metric UniqueCFT.Entropy.Sweep.Inner
open scoped ComplexConjugate

variable {S : Finset Site → ℝ} {A B : Set ℂ} {z c : ℂ} {r M : ℝ}

theorem pressure_motion (S : Finset Site → ℝ) (b : Circle) (d : ℂ)
    (h : ∀ w, rotation b w + d ∈ B ↔ w ∈ A) (z : ℂ) :
    pressure S B (rotation b z + d) = pressure S A z := by
  rw [pressure, pressure, ← integral_mul_left_eq_self _ b]
  apply integral_congr_ae
  filter_upwards with a
  apply congrArg (score S)
  ext i
  have he : rotation (b * a) (embed i) = rotation b (rotation a (embed i)) := by
    simp only [rotation_apply, Circle.coe_mul, mul_assoc]
  change rotation b z + d + rotation (b * a) (embed i) ∈ B ↔ z + rotation a (embed i) ∈ A
  rw [he, add_right_comm, ← map_add, h]

theorem pressure_translate (S : Finset Site → ℝ) (d : ℂ)
    (h : ∀ w, w + d ∈ B ↔ w ∈ A) (z : ℂ) :
    pressure S B (z + d) = pressure S A z := by
  simpa only [rotation_apply, Circle.coe_one, one_mul] using
    pressure_motion (A := A) (B := B) S 1 d (by
      simpa only [rotation_apply, Circle.coe_one, one_mul] using h) z

theorem lower_flip (hs : FlipInvariant S) {U V : Set Site}
    (h : ∀ i, horizontalFlip i ∈ V ↔ i ∈ U) : lower S V = lower S U := by
  have he (W : Finset Site) :
      observed V (horizontalFlip.finsetCongr W) =
        (observed U W).map horizontalFlip.toEmbedding := by
    ext j
    obtain ⟨i, rfl⟩ := horizontalFlip.surjective j
    have hf : horizontalFlip i ≠ 0 ↔ i ≠ 0 := by
      rw [← horizontalFlip_zero, horizontalFlip.injective.ne_iff, horizontalFlip_zero]
    simp only [Equiv.finsetCongr_apply, mem_observed, hf, Finset.mem_map,
      Equiv.toEmbedding_apply, horizontalFlip.injective.eq_iff, exists_eq_right, h]
  have hv (W : Finset Site) : increment S 0 (observed V (horizontalFlip.finsetCongr W)) =
      increment S 0 (observed U W) := by rw [he, hs.increment]
  unfold lower iInf
  apply congrArg sInf
  ext y
  constructor
  · rintro ⟨W, rfl⟩
    obtain ⟨W, rfl⟩ := horizontalFlip.finsetCongr.surjective W
    exact ⟨W, (hv W).symm⟩
  rintro ⟨W, rfl⟩
  exact ⟨_, hv W⟩

theorem pressure_reflect (hs : FlipInvariant S) (h : ∀ w, conj w ∈ B ↔ w ∈ A) (z : ℂ) :
    pressure S B (conj z) = pressure S A z := by
  rw [pressure, pressure, ← integral_inv_eq_self _ orientation]
  apply integral_congr_ae
  filter_upwards with a
  have hh (i : Site) : horizontalFlip i ∈ condition B (conj z) a⁻¹ ↔ i ∈ condition A z a := by
    simpa only [condition, mem_ofPred, rotation_apply, embed_horizontalFlip,
      Circle.coe_inv_eq_conj, map_add, map_mul] using h (z + rotation a (embed i))
  rw [score, score, lower_flip hs hh,
    lower_flip hs (U := (condition A z a)ᶜ) (V := (condition B (conj z) a⁻¹)ᶜ)
      (fun i => not_congr (hh i))]

theorem pressure_disk (hs : Submodular S) (hm : SiteBound S M) (he : ExteriorDecay S)
    (hz : dist z c = r) : pressure S (ball c r) z = rootMean S r := by
  let n := direction (z - c)
  have hn : (r : ℂ) * n = z - c := by
    rw [← hz, dist_eq_norm]
    exact norm_mul_direction _
  rw [pressure, ← integral_root S r n]
  apply integral_congr_ae
  filter_upwards with a
  apply Represents.score_eq _ hs hm he
  intro i
  change i ∈ tangentSites a n r ↔ i ≠ 0 ∧ z + rotation a (embed i) ∈ ball c r
  have hi : z + rotation a (embed i) ∈ ball c r ↔ i ∈ tangentSites a n r := by
    rw [mem_ball, dist_eq_norm, mem_tangentSites, hn, add_comm z, add_sub_assoc]
  rw [hi]
  exact ⟨fun hh => ⟨fun hi => zero_notMem_tangentSites a n r (hi ▸ hh), hh⟩, And.right⟩

end UniqueCFT.Entropy.Sweep.TwoSided
end
