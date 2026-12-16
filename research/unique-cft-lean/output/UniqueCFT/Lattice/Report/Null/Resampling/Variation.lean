module

public import UniqueCFT.Lattice.Report.Null.Resampling.Definition
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Total variation estimates of the real coordinates of a perturbed
finite-region measure. Real probabilities supply summability over
the entire word, independently of the number of patterns. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Resampling

open QFTModel.Ising3D Radial
open scoped Classical TensorProduct

abbrev Row (Y : Type) := ∀ k : ℕ, (Site → Y) → Word Y k → ℝ

structure VariationBound {Y : Type} [Fintype Y] (M : Row Y) (r : ℝ) (d : ℕ) (C : ℝ) : Prop where
  lower : 0 ≤ r
  upper : r < 1
  pos : 0 ≤ C
  total : ∀ (k : ℕ) x, ∑ z, |M k x z| ≤ C*(1+(k:ℝ))^d
  vary : ∀ (k h : ℕ), k ≤ h → ∀ x y, (∀ i ∈ box h, x i = y i) →
    ∑ z, |M k x z - M k y z| ≤ C*(1+(k:ℝ))^d * r^(h-k)

theorem weighted_total {I : Type} [Fintype I] {p c : I → ℝ} {D : ℝ}
    (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) (hc : ∀ i, |c i| ≤ D) :
    ∑ i, |p i * c i| ≤ D := by
  refine (Finset.sum_le_sum (g := fun i => p i * D) fun i _ => ?_).trans ?_
  · rw [abs_mul,abs_of_pos (hp i)]
    exact mul_le_mul_of_nonneg_left (hc i) (hp i).le
  rw [←Finset.sum_mul,hs,one_mul]

theorem weighted_gap {I : Type} [Fintype I] {p q c b : I → ℝ} {D t : ℝ}
    (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) (hD : 0 ≤ D)
    (hb : ∀ i, |b i| ≤ D) (hc : ∀ i, |c i-b i| ≤ D*t) (hq : ∑ i, |p i-q i| ≤ D*t) :
    ∑ i, |p i * c i - q i * b i| ≤ (D + D^2)*t := by
  refine (Finset.sum_le_sum (g := fun i => |p i * (c i-b i)| + |p i-q i| * D)
    fun i _ => ?_).trans ?_
  · rw [show p i * c i - q i * b i = p i*(c i-b i)+(p i-q i)*b i by ring]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ((abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _))))
  rw [Finset.sum_add_distrib,←Finset.sum_mul]
  exact (add_le_add (weighted_total hp hs hc)
    (mul_le_mul_of_nonneg_right hq hD)).trans_eq (by ring)

variable {A Y : Type} [CommRing A] [Algebra ℝ A] [Fintype Y] (B : Base A)
  (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y) (l : A →ₗ[ℝ] ℝ)

def row : Row Y := fun k x z => l (mass B w a q k x z)

theorem row_eq (k : ℕ) (x : Site → Y) (z : Word Y k) :
    row B w a q l k x z = p B w a q k x z * l (correction B w a q k x z) :=
  map_smul l _ _

theorem row_control {d : ℕ} {C : ℝ} (hc : 0 ≤ C)
    (he : ∀ k : ℕ, (∀ x z, |l (correction B w a q k x z)| ≤ C*(1+(k:ℝ))^d) ∧
      ∀ h : ℕ, k ≤ h → ∀ x y, (∀ i ∈ box h, x i = y i) →
      (∀ z, |l (correction B w a q k x z - correction B w a q k y z)| ≤
        C*(1+(k:ℝ))^d*w.value⁻¹^(h-k)) ∧
      ∑ z, |p B w a q k x z - p B w a q k y z| ≤ C*(1+(k:ℝ))^d*w.value⁻¹^(h-k)) :
    VariationBound (row B w a q l) w.value⁻¹ (d+d) (C+C^2) := by
  have hh (k : ℕ) : C*(1+(k:ℝ))^d + (C*(1+(k:ℝ))^d)^2 ≤ (C+C^2)*(1+(k:ℝ))^(d+d) := by
    rw [add_mul,mul_pow,sq ((1+(k:ℝ))^d),pow_add]
    exact add_le_add (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (le_add_of_nonneg_right (by positivity))) |>.trans_eq (mul_assoc _ _ _))
      le_rfl
  refine ⟨inv_nonneg.mpr w.pos.le,w.decay,by positivity,?_,?_⟩
  · intro k x
    simp only [row_eq]
    exact (weighted_total (p_pos B w a q k x) (p_total B w a q k x) ((he k).1 x)).trans
      ((le_add_of_nonneg_right (sq_nonneg _)).trans (hh k))
  intro k h hk x y hxy
  obtain ⟨hd,hp⟩ := (he k).2 h hk x y hxy
  simp only [map_sub] at hd
  simp only [row_eq]
  exact (weighted_gap (p_pos B w a q k x) (p_total B w a q k x) (by positivity)
    ((he k).1 y) hd hp).trans (mul_le_mul_of_nonneg_right (hh k) (pow_nonneg
      (inv_nonneg.mpr w.pos.le) _))

end UniqueCFT.Report.Null.Resampling
end
