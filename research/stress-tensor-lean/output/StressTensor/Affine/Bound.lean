module

public import StressTensor.Affine.Shrink
public import StressTensor.Unit.Crop
public import StressTensor.Affine.Norm.Main

/-! Two geometric applications of the one-cell localization estimate:
nested cutoffs on a fixed microscopic grid, and the uniform computation
box used by the two-grid comparison. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le latticeRadius)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)
open IsingI.Harnack (radius_triangle radius_symm)
open Locality (RawShrink RawEstimate Window Tail)

variable {ν : CriticalState} {A : Tensor} {s : ℕ} {x : Site} {R M L α d : ℝ}

theorem domain_window (s : ℕ) (x : Site) (hm : 0 ≤ M) :
    Window (translate x (domain s M)) x (s*M) where
  inside i hi := mem_translate.mpr (mem_box_iff_latticeRadius_le.mpr (Nat.le_floor hi))
  outer i hi := by
    have hu := (Nat.cast_le (α := ℝ)).mpr (mem_box_iff_latticeRadius_le.mp (mem_translate.mp hi))
    have hn : 0 ≤ (s:ℝ) * M := by positivity
    exact (hu.trans (Nat.floor_le hn)).trans (by linarith)

theorem domain_origin (s : ℕ) (hm : 0 ≤ M) : Window (domain s M) 0 (s*M) := by
  simpa only [ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid.translate_zero] using
    domain_window s 0 hm

theorem outer_window (hR : 0 ≤ R) (hx : x ∈ innerBox R) : Window (outerBox R) x (R/8) := by
  have hh := (Nat.cast_le (α := ℝ)).mpr (mem_box_iff_latticeRadius_le.mp hx)
  have hd : (latticeRadius x : ℝ) ≤ R/8 := hh.trans (Nat.floor_le (by positivity))
  constructor
  · intro i hi
    apply mem_box_iff_latticeRadius_le.mpr
    apply Nat.le_floor
    have ha := radius_triangle i x 0
    rw [sub_zero,sub_zero] at ha
    have hb := (Nat.cast_le (α := ℝ)).mpr ha
    rw [Nat.cast_add] at hb
    linarith only [hd,hb,hi]
  intro i hi
  have ht := (Nat.cast_le (α := ℝ)).mpr (mem_box_iff_latticeRadius_le.mp hi)
  have hr : (latticeRadius i : ℝ) ≤ R/4 := ht.trans (Nat.floor_le (by positivity))
  have ha := radius_triangle i 0 x
  rw [radius_symm 0 x, sub_zero, sub_zero] at ha
  have hb := (Nat.cast_le (α := ℝ)).mpr ha
  rw [Nat.cast_add] at hb
  linarith only [hd,hr,hb,hR]

theorem Locality.RawEstimate.cropMoment (he : RawEstimate ν A α d)
    (hα : α ≤ 1) (hd : 1 ≤ d) : CropMoment ν A := by
  intro N
  obtain ⟨B,hB,hb⟩ := he N (Nat.cast_nonneg _)
  refine ⟨B,hB.le,?_⟩
  filter_upwards [hb] with s hs ho R M hM hm x hx
  have hp : 0 < (s:ℝ) := by exact_mod_cast ho.pos
  have hm' : 1 ≤ M := by linarith
  have hr := le_mul_of_one_le_right hp.le hm'
  have hR : 0 < R := by linarith
  have hu := hs.anchored hα hd ho.pos (cropped_subset hR (zero_le_one.trans hm') hm hx)
    (outer_window hR.le hx) (domain_window s x (zero_le_one.trans hm')) hr (by linarith)
  rw [mul_div_cancel_left₀ M hp.ne'] at hu
  exact hu

theorem Locality.RawEstimate.tail (he : RawEstimate ν A α d)
    (hα : α ≤ 1) (hd : 1 ≤ d) : Tail ν A :=
  Unit.tail_of_crop (he.cropMoment hα hd)

theorem Locality.RawEstimate.mass (he : RawEstimate ν A α d)
    (hα : α ≤ 1) (hd : 1 ≤ d) : MassBound ν A :=
  (he.cropMoment hα hd).mass le_rfl (Norm.global_bound ν one_pos)

theorem Locality.RawEstimate.size (he : RawEstimate ν A α d)
    (hα : α ≤ 1) (hd : 1 ≤ d) {l ω δ τ : ℝ} (hr : Unit.Regime l ω δ τ) :
    (profile ν l ω A).Size ν l ω :=
  profile_size hr (he.mass hα hd)

theorem Locality.RawEstimate.rough (he : RawEstimate ν A α d)
    (hα : α ≤ 1) (hd : 1 ≤ d) (ρ : RealTest) : Rough ν ρ A :=
  Affine.rough ρ (he.mass hα hd) (he.cropMoment hα hd).crop

end StressTensor.Affine
end
