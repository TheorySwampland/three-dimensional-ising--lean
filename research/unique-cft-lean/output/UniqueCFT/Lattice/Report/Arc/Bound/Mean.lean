module

public import UniqueCFT.Lattice.Report.Arc.Bound.Probability
import Mathlib.Tactic.Positivity

/-! Weighted summation over all fine words with a fixed coarse
record. The real posterior pays for the sum over words, both in
the size bound and in the exterior modulus. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Posterior

open QFTModel.Ising3D Null Radial
open Resampling (growth_mono weighted_total weighted_gap)
open scoped Classical TensorProduct

variable {A Y : Type} [CommRing A] [Algebra ℝ A] [Fintype Y] {n : ℕ}
    {B : Null.Base A} (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y)
    (T : Reading B n Y)

private theorem joint {f : Grid n Y ℝ} (hf : Uniform w f) :
    ∃ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) x,
      (∀ e z, |f j x e z| ≤ C*(1+(j:ℝ))^d) ∧
      ∀ m : ℕ, size n j ≤ m → ∀ e e' : Site → Y, (∀ i ∈ box m, e i = e' i) →
      (∀ z, |f j x e z - f j x e' z| ≤ C*(1+(j:ℝ))^d*w.value⁻¹^(m-size n j)) ∧
      ∑ z, |probability w a q T j x e z - probability w a q T j x e' z| ≤
        C*(1+(j:ℝ))^d*w.value⁻¹^(m-size n j) := by
  obtain ⟨d,C,hC,hf⟩ := hf
  obtain ⟨r,D,hD,hp⟩ := probability_gap w a q T
  refine ⟨d+r,C+D,add_nonneg hC hD,fun j x => ?_⟩
  have hc := growth_mono hC (le_add_of_nonneg_right hD) (Nat.le_add_right d r) j
  have hd := growth_mono hD (le_add_of_nonneg_left hC) (Nat.le_add_left r d) j
  refine ⟨fun e z => ((hf j x).1 e z).trans hc,?_⟩
  intro m hm e e' he
  have hr := pow_nonneg (inv_nonneg.mpr w.pos.le) (m-size n j)
  exact ⟨fun z => ((hf j x).2 m hm e e' he z).trans (mul_le_mul_of_nonneg_right hc hr),
    (hp j x m hm e e' he).trans (mul_le_mul_of_nonneg_right hd hr)⟩

theorem weighted {f : Grid n Y ℝ} (hf : Uniform w f) :
    ∃ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) x e,
      (∑ z, |probability w a q T j x e z * f j x e z| ≤ C*(1+(j:ℝ))^d) ∧
      ∀ m : ℕ, size n j ≤ m → ∀ e', (∀ i ∈ box m, e i = e' i) →
      ∑ z, |probability w a q T j x e z * f j x e z -
        probability w a q T j x e' z * f j x e' z| ≤ C*(1+(j:ℝ))^d*w.value⁻¹^(m-size n j) := by
  obtain ⟨d,C,hC,he⟩ := joint w a q T hf
  have hh (j : ℕ) : C*(1+(j:ℝ))^d + (C*(1+(j:ℝ))^d)^2 ≤ (C+C^2)*(1+(j:ℝ))^(d+d) := by
    rw [add_mul,mul_pow,sq ((1+(j:ℝ))^d),pow_add]
    exact add_le_add (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (le_add_of_nonneg_right (by positivity))) |>.trans_eq (mul_assoc _ _ _))
      le_rfl
  refine ⟨d+d,C+C^2,by positivity,fun j x e => ⟨?_,?_⟩⟩
  · exact (weighted_total (probability_pos w a q T j x e) (probability_total w a q T j x e)
      ((he j x).1 e)).trans ((le_add_of_nonneg_right (sq_nonneg _)).trans (hh j))
  intro m hm e' hee
  obtain ⟨hd,hp⟩ := (he j x).2 m hm e e' hee
  exact (weighted_gap (probability_pos w a q T j x e) (probability_total w a q T j x e)
    (by positivity) ((he j x).1 e') hd hp).trans
      (mul_le_mul_of_nonneg_right (hh j) (pow_nonneg (inv_nonneg.mpr w.pos.le) _))

theorem mean_component {f : Grid n Y A} (hf : Component w f) :
    Component (n := n) w
      (fun j x e _ => ∑ z, probability w a q T j x e z • f j x e z) := by
  intro l
  simp only [map_sum,map_smul,smul_eq_mul]
  obtain ⟨d,C,hC,he⟩ := weighted w a q T (hf l)
  refine ⟨d,C,hC,fun j x => ⟨fun e _ => ?_,?_⟩⟩
  · exact (Finset.abs_sum_le_sum_abs _ _).trans (he j x e).1
  intro m hm e e' hee _
  rw [←Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((he j x e).2 m hm e' hee)

end UniqueCFT.Report.Arc.Posterior
end
