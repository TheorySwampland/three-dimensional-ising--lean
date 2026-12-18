module

public import StressTensor.Affine.Rotated.Index.Geometry
public import StressTensor.Affine.Rotated.Column
public import StressTensor.Affine.Translation.Priority
public import StressTensor.Affine.Translation.Power
import StressTensor.Affine.Norm.Main

/-! Translating the center of the affine velocity adds a constant speed.
The mixed rotated and axial priority increment inherits the translation
power uniformly in both centers and in the commensurable orientation. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Rotated

open Filter QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Report.Response (size)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open IsingI.Harnack (radius_symm radius_triangle)
open Exchange
open Translation (mean_score_power size_centered size_double size_constant translation
  exponent exponent_pos)

def Displacement (ν : CriticalState) (A : Tensor) : Prop :=
  ∃ η κ B : ℝ, 0 < η ∧ 0 < κ ∧ 0 ≤ B ∧
    ∀ᶠ s : ℕ in atTop, ∀ R : ℝ, 64*(s:ℝ) ≤ R → R/s ≤ (s:ℝ)^η →
      ∀ (f : Frame s) (x y : Site), x ∈ box ⌊R/3⌋₊ → y ∈ box ⌊R/3⌋₊ →
        size ν (f.cross ν (outerBox R) (UniqueCFT.Sharp.amplitude ν s) x y
          (fun _ => velocity A x y)) ≤ B * (R/s) * (s:ℝ)^(-κ)

private theorem bounded_velocity {A : Tensor} {B R s : ℝ} {x y : Site}
    (hs : 0 < s) (hR : 0 ≤ R) (hb : 0 ≤ B) (hB : ∀ i j, |A i j| ≤ B)
    (hx : x ∈ box ⌊R/3⌋₊) (hy : y ∈ box ⌊R/3⌋₊) (d : Fin 3) :
    |velocity A x y d / s| ≤ 2*B*(R/s) := by
  have hr := radius_triangle y 0 x
  rw [radius_symm 0 x, sub_zero, sub_zero] at hr
  have hr' : (latticeRadius (y-x):ℝ) ≤ (⌊R/3⌋₊:ℝ) + ⌊R/3⌋₊ := by
    exact_mod_cast hr.trans (Nat.add_le_add (mem_box_iff_latticeRadius_le.mp hy)
      (mem_box_iff_latticeRadius_le.mp hx))
  have hd : (latticeRadius (y-x):ℝ) ≤ 2*R/3 := by
    linarith only [hr', Nat.floor_le (show 0 ≤ R/3 by positivity)]
  rw [abs_div, abs_of_pos hs, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ((Partition.velocity_bound hB x y d).trans ?_) hs.le
  exact (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 3*B)).trans_eq (by ring)

theorem displacement_of_power (ν : CriticalState) (A : Tensor)
    (h : Translation.Power ν 27 3) : Displacement ν A := by
  obtain ⟨η,κ,C,hη,hκ,hC,hp⟩ := h
  obtain ⟨B,hb,hB⟩ := Partition.tensor_bound A
  let δ := min exponent (η/2)
  have hδ : 0 < δ := lt_min exponent_pos (by positivity)
  refine ⟨δ, κ, 48*B*C, hδ, hκ, by positivity, ?_⟩
  have hpow := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((tendsto_rpow_atTop hδ).eventually (eventually_ge_atTop 16))
  filter_upwards [hp, geometry_grid ν, eventually_ge_atTop 1, hpow] with s hp' hg hs h16
  intro R hR hM f x y hx hy
  have hs₁ : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hs' := zero_lt_one.trans_le hs₁
  have hR' : 0 ≤ R := by linarith only [hs',hR]
  have h₁ : 1 ≤ R/s := (le_div_iff₀ hs').mpr (by linarith only [hR,hs'])
  have h₂ : R/s ≤ (s:ℝ)^exponent := hM.trans
    (Real.rpow_le_rpow_of_exponent_le hs₁ (min_le_left _ _))
  have h₃ : 16*(R/s) ≤ (s:ℝ)^η := by
    refine (mul_le_mul h16 hM (by positivity) (by positivity)).trans ?_
    rw [← Real.rpow_add hs']
    exact Real.rpow_le_rpow_of_exponent_le hs₁
      (by linarith only [show δ ≤ η/2 from min_le_right _ _])
  have hp'' := hp' _ (by linarith only [h₁] : 1 ≤ 16*(R/s)) h₃
    (outerBox R) 0 (strength ν s)
  refine (size_constant hs' (by positivity : 0 ≤ 2*B*(R/s))
    (bounded_velocity hs' hR' hb hB hx hy)
    (f.cross ν (outerBox R) (UniqueCFT.Sharp.amplitude ν s) x y) (f.cross_local _ _ _ _ _)
    (C := 2*(2*(2*(C * (s:ℝ)^(-κ))))) ?_).trans_eq (by ring)
  intro e
  refine size_double _ _ _ (fun P Q => grid_local _ _ _ _ _ P Q _) ?_
  intro P Q
  exact (size_centered _ _ _ _ _).trans (mul_le_mul_of_nonneg_left
    (hp'' _ e (hg R hR h₂ f x y P Q e)) zero_le_two)

theorem displacement (ν : CriticalState) (A : Tensor) (hσ : Norm.TranslationBound ν 27) :
    Displacement ν A :=
  displacement_of_power ν A (mean_score_power ν (by norm_num : (0:ℝ) < 27) 3 hσ)

theorem displacement_bound (ν : CriticalState) (A : Tensor) : Displacement ν A :=
  displacement ν A (Norm.translation_bound ν (by norm_num))

end StressTensor.Affine.Rotated
end
