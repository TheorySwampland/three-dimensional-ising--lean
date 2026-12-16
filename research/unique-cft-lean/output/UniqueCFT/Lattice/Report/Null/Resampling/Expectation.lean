module

public import UniqueCFT.Lattice.Report.Null.Resampling.Distance
public import UniqueCFT.Lattice.Report.Null.Resampling.Coordinates
public import UniqueCFT.Lattice.Report.Null.Resampling.Variation
import Mathlib.Tactic.Positivity

/-! Averaging preserves the box estimates. The variation of the
averaging law is paid once, independently of the number of words. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Resampling

open QFTModel.Ising3D Radial
open scoped Classical TensorProduct

variable {A Y : Type} [CommRing A] [Algebra ℝ A] [Fintype Y]
    (B : Base A) (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y)

theorem joint_control {f : Family Y ℝ} (hf : Controlled w f) :
    ∃ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
      (∀ x z, |f k x z| ≤ C*(1+(k:ℝ))^d) ∧
      ∀ h : ℕ, k ≤ h → ∀ x y : Site → Y, (∀ i ∈ box h, x i = y i) →
      (∀ z, |f k x z - f k y z| ≤ C*(1+(k:ℝ))^d*w.value⁻¹^(h-k)) ∧
      ∑ z, |p B w a q k x z - p B w a q k y z| ≤ C*(1+(k:ℝ))^d*w.value⁻¹^(h-k) := by
  obtain ⟨d,C,hC,hf⟩ := hf
  obtain ⟨e,D,hD,hp⟩ := p_variation B w a q
  refine ⟨d+e,C+D,add_nonneg hC hD,fun k => ?_⟩
  have hc := growth_mono hC (le_add_of_nonneg_right hD) (Nat.le_add_right d e) k
  have hd := growth_mono hD (le_add_of_nonneg_left hC) (Nat.le_add_left e d) k
  refine ⟨fun x z => ((hf k).1 x z).trans hc,?_⟩
  intro h hk x y hxy
  have hr := pow_nonneg (inv_nonneg.mpr w.pos.le) (h-k)
  exact ⟨fun z => ((hf k).2 h hk x y hxy z).trans (mul_le_mul_of_nonneg_right hc hr),
    (hp k h hk x y hxy).trans (mul_le_mul_of_nonneg_right hd hr)⟩

theorem average_controlled {f : Family Y ℝ} (hf : Controlled w f) :
    Controlled w (fun k x _ => ∑ z, p B w a q k x z * f k x z) := by
  obtain ⟨d,C,hC,he⟩ := joint_control B w a q hf
  have hh (k : ℕ) : C*(1+(k:ℝ))^d + (C*(1+(k:ℝ))^d)^2 ≤ (C+C^2)*(1+(k:ℝ))^(d+d) := by
    rw [add_mul,mul_pow,sq ((1+(k:ℝ))^d),pow_add]
    exact add_le_add (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (le_add_of_nonneg_right (by positivity))) |>.trans_eq (mul_assoc _ _ _))
      le_rfl
  refine ⟨d+d,C+C^2,by positivity,fun k => ⟨fun x _ => ?_,?_⟩⟩
  · exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((weighted_total (p_pos B w a q k x) (p_total B w a q k x) ((he k).1 x)).trans
        ((le_add_of_nonneg_right (sq_nonneg _)).trans (hh k)))
  intro h hk x y hxy _
  obtain ⟨hd,hp⟩ := (he k).2 h hk x y hxy
  rw [←Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((weighted_gap (p_pos B w a q k x) (p_total B w a q k x) (by positivity)
      ((he k).1 y) hd hp).trans (mul_le_mul_of_nonneg_right (hh k) (pow_nonneg
        (inv_nonneg.mpr w.pos.le) _)))

theorem average_coordinates {f : Family Y A} (hf : Coordinates w f) :
    Coordinates w (fun k x _ => ∑ z, p B w a q k x z • f k x z) := by
  intro l
  simp only [map_sum,map_smul,smul_eq_mul]
  exact average_controlled B w a q (hf l)

end UniqueCFT.Report.Null.Resampling
end
