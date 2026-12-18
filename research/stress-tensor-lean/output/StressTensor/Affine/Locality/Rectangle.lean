module

public import StressTensor.Affine.Locality.Piece
import Mathlib.Tactic.Linarith

/-! Rapid decay of a double replacement under arbitrary supported
differences in the two setting directions. The origin z of an affine
velocity may be either one of the cell centers. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Locality

open MeasureTheory QFTModel.Ising3D UniqueCFT.Observation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open IsingI.Harnack (radius_triangle radius_symm)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ν : CriticalState} {D : Finset Site} {a b c f : Setting D}
    {s : ℕ} {α d l H K B N C L W X : ℝ} {y z : Site} {v : Velocity}
    {R : Action ν D μ s α d l (H*B) (N+7) C}

theorem sum_pos (hK : 0 < K) (hC : 0 < C) (N : ℝ) :
    0 < total K (factor C (N+7)) :=
  mul_pos (factor_pos hC _) (mul_pos hK Partition.sumConstant_pos)

theorem Layout.estimate (h : Layout R a b c f y L W X)
    (hs : 0 < s) (hl : l ≤ 1) (hK : 0 < K) (hC : 0 < C) (hB : 0 ≤ B) (hN : 0 ≤ N)
    (hp : PartitionAt s l H K) (hz : (latticeRadius (z-y):ℝ) ≤ X) (hv : Moderate z s B v) :
    L2Bound μ (R.rectangle a b c f v)
      (total K (factor C (N+7)) * (1 + X/s)^(-N)) := by
  have hzy := hz.trans (h.distance.trans (mul_le_mul_of_nonneg_left h.nested (by norm_num)))
  have hd (i : Site) : (latticeRadius (i-z):ℝ) ≤ (latticeRadius (i-y):ℝ) + latticeRadius (z-y) := by
    rw [radius_symm z y]
    exact_mod_cast radius_triangle i y z
  have hD (i) (hi : i ∈ D) : (latticeRadius (i-z):ℝ) ≤ 32*L := by
    linarith only [hd i, h.big.outer i hi, hzy]
  refine collect hs hK.le (factor_pos hC _).le h.pos hN hp (h.small.trans h.nested) hD hB hv
    (R.rectangle a b c f) (fun _ he => R.rectangle_congr a b c f he) ?_
  intro o ho u hu _
  have ho' : (latticeRadius (o-y):ℝ) ≤ (latticeRadius (o-z):ℝ) + latticeRadius (z-y) := by
    exact_mod_cast radius_triangle o z y
  exact h.cost hs hl hC (by positivity) hz (by linarith only [ho', ho, hzy]) hu

theorem Change.remote {x : Site} (h : Change a b x s) :
    Remote a b y s (latticeRadius (x-y)) := by
  intro i hi
  have ht := radius_triangle x i.val y
  rw [radius_symm x i.val] at ht
  have hu : latticeRadius (i.val-y) + 3*s < latticeRadius (x-y) := by exact_mod_cast hi
  exact h i (by omega)

theorem layout_spatial {x : Site} (R : Action ν D μ s α d l (H*B) (N+7) C)
    (hs : (s:ℝ) ≤ L) (hw : Window D y L) (hx : (latticeRadius (x-y):ℝ) ≤ 16*L)
    (ha : Valid ν s α d a) (hb : Valid ν s α d b) (hc : Valid ν s α d c) (hf : Valid ν s α d f)
    (hab : Change a b x s) (hcf : Change c f x s) (hac : Change a c y s) (hbf : Change b f y s)
    (hl : R.link a b) (hr : R.link c f) (ht : R.link a c) (hu : R.link b f) :
    Layout R a b c f y L L (latticeRadius (x-y)) :=
  ⟨hw, hs, le_rfl, Nat.cast_nonneg _, hx, ha, hb.allowed, hc, hf.allowed,
    fun i hi _ => hb.lower i hi, fun i hi _ => hw.outer i hi, fun i hi _ => hw.outer i hi,
    hab.remote, hcf.remote, hac, hbf, hl, hr, ht, hu⟩

variable {E : Finset Site}

theorem crop_remote (a : Setting D) (he : Window E y W) (s : ℕ) :
    Remote a (a.crop E) y s W := by
  intro i hi
  have hm := he.inside i.val (by linarith only [hi, Nat.cast_nonneg (α := ℝ) s])
  simp [Setting.crop, padded, hm]

theorem crop_reach (a : Setting D) (he : Window E y W) : Reach (a.crop E) y W := by
  intro i _ h
  exact he.outer i (by by_contra hn; exact h (by simp [Setting.crop, padded, hn]))

theorem Change.crop (h : Change a c y s) (E : Finset Site) :
    Change (a.crop E) (c.crop E) y s := by
  intro i hi
  obtain ⟨h₁, h₂⟩ := h i hi
  exact ⟨by simp only [Setting.crop, padded, h₁], h₂⟩

theorem layout_crop (R : Action ν D μ s α d l (H*B) (N+7) C)
    (hs : (s:ℝ) ≤ W) (hn : W ≤ L) (hw : Window D y L) (he : Window E y W)
    (ha : Valid ν s α d a) (hc : Valid ν s α d c) (hac : Change a c y s)
    (hl : R.link a (a.crop E)) (hr : R.link c (c.crop E))
    (ht : R.link a c) (hu : R.link (a.crop E) (c.crop E)) :
    Layout R a (a.crop E) c (c.crop E) y L W W := by
  have hp := (Nat.cast_nonneg s).trans hs
  refine ⟨hw, hs, hn, hp, by linarith, ha, ha.allowed.crop E, hc, hc.allowed.crop E,
    ?_, crop_reach a he, crop_reach c he, crop_remote a he s, crop_remote c he s,
    hac, hac.crop E, hl, hr, ht, hu⟩
  intro i hi h
  simpa only [Setting.crop, padded, ite_eq_left (he.inside i h)] using ha.lower i hi

theorem Layout.shrink (h : Layout R a (a.crop E) c (c.crop E) y L W W)
    (hs : 0 < s) (hl : l ≤ 1) (hK : 0 < K) (hC : 0 < C) (hB : 0 ≤ B) (hN : 0 ≤ N)
    (hp : PartitionAt s l H K) (hv : Moderate y s B v) :
    L2Bound μ (R.rectangle a (a.crop E) c (c.crop E) v)
      (total K (factor C (N+7)) * (W/s)^(-N)) := by
  have hw := (Nat.cast_pos.mpr hs).trans_le h.small
  have hz : (latticeRadius (y-y):ℝ) ≤ W := by
    rw [sub_self, ConstructiveQFT.Model.Ising3D.ScalingLimit.latticeRadius_eq_zero.mpr rfl, Nat.cast_zero]
    exact hw.le
  exact (h.estimate hs hl hK hC hB hN hp hz hv).mono
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
      (le_add_of_nonneg_left zero_le_one) (neg_nonpos.mpr hN)) (sum_pos hK hC N).le)

end StressTensor.Affine.Locality
end
