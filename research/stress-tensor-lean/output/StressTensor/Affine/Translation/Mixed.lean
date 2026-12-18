module

public import StressTensor.Affine.Translation.Priority
public import StressTensor.Affine.Translation.Power
public import StressTensor.Affine.Edge.Exchange
import StressTensor.Affine.Norm.Main

/-! A small-domain estimate for either mixed grid increment. The power
is uniform in the displacement, the masks and the comparable widths. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Translation

open Filter QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Report.Response (size)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open IsingI.Harnack (radius_symm radius_triangle)
open Exchange

private theorem velocity_box {A : Tensor} {B R t : ℝ} (ht : 0 < t) (hR : 0 ≤ R)
    (hb : 0 ≤ B) (hB : ∀ i j, |A i j| ≤ B) {x y : Site}
    (hx : x ∈ box ⌊R/3⌋₊) (hy : y ∈ box ⌊R/3⌋₊) (d : Fin 3) :
    |velocity A x y d / t| ≤ 2*B*(R/t) := by
  have hr := radius_triangle y 0 x
  rw [radius_symm 0 x, sub_zero, sub_zero] at hr
  have hr' : (latticeRadius (y-x):ℝ) ≤ (⌊R/3⌋₊:ℝ) + ⌊R/3⌋₊ := by
    exact_mod_cast hr.trans (Nat.add_le_add (mem_box_iff_latticeRadius_le.mp hy)
      (mem_box_iff_latticeRadius_le.mp hx))
  have hd : (latticeRadius (y-x):ℝ) ≤ 2*R/3 := by
    linarith [Nat.floor_le (show 0 ≤ R/3 by positivity)]
  rw [abs_div, abs_of_pos ht, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ((Partition.velocity_bound hB x y d).trans ?_) ht.le
  exact (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 3*B)).trans_eq (by ring)

theorem uniform_displacement_of_power (ν : CriticalState) (h : Power ν 27 3) :
  ∃ η κ : ℝ, 0 < η ∧ 0 < κ ∧ ∀ A : Tensor, ∃ B : ℝ, 0 ≤ B ∧
    ∀ᶠ s : ℕ in atTop, ∀ (t : ℕ) (R : ℝ), s ≤ t → t ≤ 3*s →
      64*(t:ℝ) ≤ R → R/t ≤ (s:ℝ)^η →
      ∀ (m : Exchange.Mode) (x y : Site), x ∈ box ⌊R/3⌋₊ → y ∈ box ⌊R/3⌋₊ →
        size ν (Exchange.mixed ν m (outerBox R) s t x y (fun _ => velocity A x y)) ≤
          B * (R/t) * (s:ℝ)^(-κ) := by
  obtain ⟨η,κ,C,hη,hκ,hC,hp⟩ := h
  obtain ⟨s₀,h₀⟩ := eventually_atTop.mp
    ((hp.and (Edge.geometry_grid ν)).and (Edge.geometry_precision ν))
  let δ := min exponent (η/2)
  have hδ : 0 < δ := lt_min exponent_pos (by positivity)
  refine ⟨δ, κ, hδ, hκ, ?_⟩
  intro A
  obtain ⟨B,hb,hB⟩ := Partition.tensor_bound A
  refine ⟨48*B*C, by positivity, ?_⟩
  have hpow := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((tendsto_rpow_atTop hδ).eventually (eventually_ge_atTop 8))
  filter_upwards [eventually_ge_atTop s₀, eventually_ge_atTop 1, hpow] with s hs₀ hs₁ h8
  intro t R hst hts hR hM m x y hx hy
  obtain ⟨⟨hp',hg⟩,hq⟩ := h₀ t (hs₀.trans hst)
  have hs : 1 ≤ (s:ℝ) := by exact_mod_cast hs₁
  have hs' := zero_lt_one.trans_le hs
  have hst' : (s:ℝ) ≤ t := by exact_mod_cast hst
  have ht := hs'.trans_le hst'
  have hR' : 0 ≤ R := by linarith
  have h₁ : 1 ≤ R/t := (le_div_iff₀ ht).mpr (by linarith)
  have h₂ : R/t ≤ (t:ℝ)^exponent := hM.trans
    ((Real.rpow_le_rpow_of_exponent_le hs (min_le_left exponent (η/2))).trans
      (Real.rpow_le_rpow hs'.le hst' exponent_pos.le))
  have h₃ : 8*(R/t) ≤ (t:ℝ)^η := by
    calc
      _ ≤ (s:ℝ)^δ * (s:ℝ)^δ := mul_le_mul h8 hM (by positivity) (by positivity)
      _ = (s:ℝ)^(δ+δ) := (Real.rpow_add hs' _ _).symm
      _ ≤ (s:ℝ)^η := Real.rpow_le_rpow_of_exponent_le hs (by
        have : δ ≤ η/2 := min_le_right _ _
        linarith)
      _ ≤ _ := Real.rpow_le_rpow hs'.le hst' hη.le
  have hp'' := hp' _ (by linarith : 1 ≤ 8*(R/t)) h₃ (outerBox R) 0
  have hdec : (t:ℝ)^(-κ) ≤ (s:ℝ)^(-κ) :=
    Real.rpow_le_rpow_of_nonpos hs' hst' (by linarith)
  have he (b : Site → ℝ) (S : Finset ↥(outerBox R)) (e : Fin 3)
      (hgeom : Geometry ν 27 3 t (8*(R/t)) (outerBox R) 0 b S e) :
      size ν (centered ν (outerBox R) b S (translation t e)) ≤ 2 * (C * (s:ℝ)^(-κ)) :=
    (size_centered _ _ _ _ _).trans (mul_le_mul_of_nonneg_left
      ((hp'' b S e hgeom).trans (mul_le_mul_of_nonneg_left hdec hC.le)) (by norm_num))
  refine (size_constant ht (by positivity : 0 ≤ 2*B*(R/t)) (velocity_box ht hR' hb hB hx hy)
    (mixed ν m (outerBox R) s t x y) (mixed_local _ _ _ _ _ _ _)
    (C := 2*(2*(2*(C * (s:ℝ)^(-κ))))) ?_).trans_eq (by ring)
  intro e
  cases m
  · exact size_double _ _ _ (fun P Q => grid_local _ _ _ _ _ P Q _)
      (fun P Q => he _ _ _ (hg s R hst hts hR h₂ x y P Q e))
  exact size_double _ _ _ (fun P Q => precision_local _ _ _ _ P Q _)
    (fun P Q => he _ _ _ (hq s R hst hts hR h₂ x y P Q e))

theorem uniform_displacement (ν : CriticalState) :
  ∃ η κ : ℝ, 0 < η ∧ 0 < κ ∧ ∀ A : Tensor, ∃ B : ℝ, 0 ≤ B ∧
    ∀ᶠ s : ℕ in atTop, ∀ (t : ℕ) (R : ℝ), s ≤ t → t ≤ 3*s →
      64*(t:ℝ) ≤ R → R/t ≤ (s:ℝ)^η →
      ∀ (m : Exchange.Mode) (x y : Site), x ∈ box ⌊R/3⌋₊ → y ∈ box ⌊R/3⌋₊ →
        size ν (Exchange.mixed ν m (outerBox R) s t x y (fun _ => velocity A x y)) ≤
          B * (R/t) * (s:ℝ)^(-κ) :=
  uniform_displacement_of_power ν (mean_score_power ν (by norm_num : (0:ℝ) < 27) 3
    (Norm.translation_bound ν (by norm_num)))

theorem displacement_of_power (ν : CriticalState) (A : Tensor) (h : Power ν 27 3) :
    Displacement ν A := by
  obtain ⟨η,κ,hη,hκ,hA⟩ := uniform_displacement_of_power ν h
  obtain ⟨B,hB,hu⟩ := hA A
  exact ⟨η,κ,B,hη,hκ,hB,hu⟩

theorem displacement (ν : CriticalState) (A : Tensor) (hσ : Norm.TranslationBound ν 27) :
    Displacement ν A :=
  displacement_of_power ν A (mean_score_power ν (by norm_num : (0:ℝ) < 27) 3 hσ)

end StressTensor.Affine.Translation
end

