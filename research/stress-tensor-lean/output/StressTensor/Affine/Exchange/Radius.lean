module

public import StressTensor.Affine.Exchange.Bounds

/-! Simultaneous integer choices for the two support cutoffs. Rows at
distance at most kt are retained and the comparison box has radius 4kt.
The exterior separation is fixed at the common macroscopic scale. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Exchange

open QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)
open IsingI.Harnack (radius_symm)

def core (R : ℝ) := box ⌊R/6⌋₊

structure Radius (b : ℕ) (R : ℝ) (t k : ℕ) (c : ℝ) : Prop where
  positive : 0 < c
  count : 0 < k
  distant : c*R ≤ (k:ℝ)*t
  margin : (k:ℝ)*t ≤ R/64
  layers : b*(4*k*t) ≤ ⌊R/4⌋₊

variable {b s t k : ℕ} {R c : ℝ} {x y : Site}

theorem exists_radius (b : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {s t : ℕ} {R : ℝ}, Widths R s t → (t:ℝ)/R ≤ c →
      ∃ k : ℕ, Radius b R t k c := by
  let c : ℝ := 1/(128*((b:ℝ)+1))
  have hc : 0 < c := by unfold c; positivity
  have he : (128*((b:ℝ)+1))*c = 1 := by
    unfold c
    field_simp
  refine ⟨c,hc,?_⟩
  intro s t R h hs
  let k := ⌊2*c*R/t⌋₊
  have hr := h.pos
  have ht : 0 < (t:ℝ) := by exact_mod_cast h.odd'.pos
  have hu : (k:ℝ)*t ≤ 2*c*R :=
    (le_div_iff₀ ht).mp (Nat.floor_le (by positivity))
  have hl : 2*c*R < ((k:ℝ)+1)*t := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one _)
  have hk : c*R ≤ (k:ℝ)*t := by linarith only [hl, (div_le_iff₀ hr).mp hs]
  have hk' : 0 < k := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, Nat.cast_zero, zero_mul] at hk
    exact not_le.mpr (by positivity) hk
  refine ⟨k,hc,hk',hk,hu.trans ?_,Nat.le_floor ?_⟩
  · have hd : 2*c ≤ 1/64 := by nlinarith [mul_nonneg (Nat.cast_nonneg b) hc.le]
    linarith only [mul_le_mul_of_nonneg_right hd hr.le]
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  have hd : 8*(b:ℝ)*c ≤ 1/4 := by linarith
  linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg b),
    mul_le_mul_of_nonneg_right hd hr.le]

theorem Widths.barrier (h : Widths R s t) : R ≤ 8 * (⌊R/4⌋₊:ℝ) := by
  linarith [Nat.lt_floor_add_one (R/4), h.radius]

theorem Widths.separated (h : Widths R s t) (hy : y ∈ core R)
    {T : Finset Site} (hT : Outside R T) (i : Site) (hi : i ∈ T) :
    ⌊R/4⌋₊ ≤ latticeRadius (i-y) := by
  have hr := h.pos
  have ht := hT i hi
  rw [Unit.norm_location hr] at ht
  exact Nat.floor_le_of_le (by
    linarith only [triangle_zero i y, (lt_div_iff₀ hr).mp ht, radius_of_mem (by positivity) hy, hr])

theorem Widths.core_inside (h : Widths R s t) (hy : y ∈ core R) :
    4*latticeRadius (-y) ≤ 3*⌊R/4⌋₊ := by
  have hr := h.pos
  have he : latticeRadius (-y) = latticeRadius y := by
    simpa only [zero_sub, sub_zero] using radius_symm 0 y
  rw [he]
  have hl := radius_of_mem (by positivity) hy
  exact_mod_cast (by linarith [Nat.lt_floor_add_one (R/4), h.radius] :
    4*(latticeRadius y:ℝ) ≤ 3*(⌊R/4⌋₊:ℝ))

theorem Radius.fits (a : Radius b R t k c) (hr : 0 < R) (hy : y ∈ core R) :
    box (4*k*t) ⊆ translate (-y) (outerBox R) := by
  intro x hx
  rw [mem_translate, sub_neg_eq_add]
  have he : (latticeRadius x:ℝ) ≤ (4:ℝ)*k*t := by
    exact_mod_cast mem_box_iff_latticeRadius_le.mp hx
  have hu := triangle_zero (x+y) y
  rw [add_sub_cancel_right] at hu
  exact mem_of_radius (by
    linarith only [hu, he, a.margin, radius_of_mem (by positivity) hy, hr])

theorem Radius.translated_fits (a : Radius b R t k c) (hr : 0 < R) (hy : y ∈ core R) :
    translate y (box (4*k*t)) ⊆ outerBox R := by
  intro z hz
  have hf := mem_translate.mp (a.fits hr hy (mem_translate.mp hz))
  simpa only [sub_neg_eq_add, sub_add_cancel] using hf

theorem Radius.near_core (a : Radius b R t k c) (hr : 0 < R)
    (hw : x ∈ innerBox R ∨ y ∈ innerBox R) (hd : latticeRadius (x-y) ≤ k*t) :
    y ∈ core R := by
  have he : (latticeRadius (x-y):ℝ) ≤ (k:ℝ)*t := by exact_mod_cast hd
  apply mem_of_radius
  rcases hw with hx | hy
  · have hu := triangle_zero y x
    rw [radius_symm y x] at hu
    linarith only [hu, he, a.margin, radius_of_mem (by positivity) hx, hr]
  linarith only [radius_of_mem (by positivity) hy, hr]

end StressTensor.Affine.Exchange
end
