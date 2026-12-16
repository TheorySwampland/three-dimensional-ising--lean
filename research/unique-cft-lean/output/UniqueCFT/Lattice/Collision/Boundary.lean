module

public import UniqueCFT.Lattice.Contact.Project
public import UniqueCFT.Lattice.Mixing.Double
import Mathlib.Tactic.Ring

/-!
# Boundary predictions for the finite spin model

All predictions are ordinary finite sums at zero field. A larger
boundary can be read after independently projecting observables in
separated inner boxes. No symmetry of the ambient domain is required.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Lattice.Collision

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI.Harnack Mixing Contact
open scoped Classical

/-- Spin tests on a finite domain. -/
abbrev Test (D : Finset Site) := (↥D → Bool) → ℝ

/-- Zero-field mean in the finite domain. -/
abbrev expectation (D : Finset Site) (F : Test D) : ℝ :=
  DSS.average (coupling (graph D)) 0 F

/-- Prediction from one cubic boundary at zero field. -/
abbrev predict (D : Finset Site) (o : Site) (r : ℕ) (F : Test D) : Test D :=
  project (coupling (graph D)) (surface D o r) F

variable {D : Finset Site} {o p z : Site} {r s R : ℕ} {F G : Test D} {M : ℝ}

theorem predict_local (D : Finset Site) (o : Site) (r : ℕ) (F : Test D) :
    SpinLocal (inside D o r) (predict D o r F) :=
  (project_local _ _ _).mono (surface_subset_inside D o r)

theorem predict_le (h : ∀ σ, |F σ| ≤ M) (σ : ↥D → Bool) : |predict D o r F σ| ≤ M := by
  unfold predict project
  rw [abs_div, abs_of_pos (observed_pos _ _ _), div_le_iff₀ (observed_pos _ _ _)]
  unfold observed
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ => ?_)
  split
  · rw [abs_mul, abs_of_pos (DSS.mass_pos _ _ _), mul_one, mul_comm M]
    exact mul_le_mul_of_nonneg_left (h τ) (DSS.mass_pos _ _ _).le
  · simp

theorem predict_const (D : Finset Site) (o : Site) (r : ℕ) (c : ℝ) (σ : ↥D → Bool) :
    predict D o r (fun _ => c) σ = c := by
  unfold predict project
  rw [div_eq_iff (observed_pos _ _ _).ne']
  unfold observed
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  split <;> ring

theorem predict_scale (D : Finset Site) (o : Site) (r : ℕ) (c : ℝ)
    (F : Test D) (σ : ↥D → Bool) :
    predict D o r (fun τ => c * F τ) σ = c * predict D o r F σ := by
  unfold predict project observed
  simp only [← mul_div_assoc, Finset.mul_sum, mul_ite, mul_zero, mul_left_comm c]

theorem predict_sub (D : Finset Site) (o : Site) (r : ℕ)
    (F G : Test D) (σ : ↥D → Bool) :
    predict D o r (fun τ => F τ - G τ) σ = predict D o r F σ - predict D o r G σ := by
  unfold predict project observed
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun τ _ => ?_
  split <;> simp [mul_sub]

/-- A prediction can replace a local factor in any larger boundary
prediction when the other factor is exterior to the inner cube. -/
theorem predict_insert (hf : SpinLocal (inside D o r) F) (hg : SpinLocal (outside D o r) G)
    (hR : surface D z R ⊆ outside D o r) :
    predict D z R (fun σ => F σ * G σ) =
      predict D z R (fun σ => predict D o r F σ * G σ) := by
  funext σ
  unfold predict
  rw [project_eq, project_eq]
  simp only [mul_assoc]
  rw [average_project_inside D o r F _ hf
    (hg.mul ((patternTest_local _ _).mono hR))]

/-- Tower property for nested cubic boundaries. -/
theorem predict_tower (hf : SpinLocal (inside D o r) F)
    (hR : surface D z R ⊆ outside D o r) :
    predict D z R (predict D o r F) = predict D z R F := by
  simpa only [mul_one] using
    (predict_insert (G := fun _ => 1) hf (fun _ _ _ => rfl) hR).symm

/-- The geometry needed to replace both factors. -/
structure Separated (D : Finset Site) (o : Site) (r : ℕ) (p : Site) (s : ℕ) : Prop where
  left : inside D o r ⊆ outside D p s
  right : inside D p s ⊆ outside D o r

theorem separated_of_dist (D : Finset Site) (h : r + s ≤ latticeRadius (p - o)) :
    Separated D o r p s := by
  refine ⟨inside_subset_outside D o p r s h, inside_subset_outside D p o s r ?_⟩
  rwa [add_comm, radius_symm o p]

theorem surface_outside (D : Finset Site) (h : latticeRadius (o - z) + r ≤ R) :
    surface D z R ⊆ outside D o r := by
  intro i hi
  apply mem_outside.mpr
  have hd := radius_triangle i.val o z
  have he := mem_surface.mp hi
  omega

/-- Independent inner projections give a product estimate conditional
on the larger boundary. -/
theorem predict_pair (hf : SpinLocal (inside D o r) F) (hg : SpinLocal (inside D p s) G)
    (hsep : Separated D o r p s) (ho : surface D z R ⊆ outside D o r)
    (hp : surface D z R ⊆ outside D p s) :
    predict D z R (fun σ => F σ * G σ) =
      predict D z R (fun σ => predict D o r F σ * predict D p s G σ) := by
  rw [predict_insert hf (hg.mono hsep.right) ho]
  simp_rw [mul_comm (predict D o r F _)]
  exact predict_insert hg ((predict_local _ _ _ _).mono hsep.left) hp

variable {B C : ℝ}

theorem predict_pair_le (hf : SpinLocal (inside D o r) F) (hg : SpinLocal (inside D p s) G)
    (hsep : Separated D o r p s) (ho : surface D z R ⊆ outside D o r)
    (hp : surface D z R ⊆ outside D p s)
    (hF : ∀ σ, |predict D o r F σ| ≤ B) (hG : ∀ σ, |predict D p s G σ| ≤ C)
    (σ : ↥D → Bool) : |predict D z R (fun τ => F τ * G τ) σ| ≤ B * C := by
  rw [predict_pair hf hg hsep ho hp]
  apply predict_le _ σ
  intro τ
  rw [abs_mul]
  exact mul_le_mul (hF τ) (hG τ) (abs_nonneg _) ((abs_nonneg _).trans (hF τ))

/-- Three separated boxes, with none of their pair unions required to
lie in a box disjoint from the third. -/
theorem predict_triple_le {q : Site} {t : ℕ} {H : Test D}
    (hf : SpinLocal (inside D o r) F) (hg : SpinLocal (inside D p s) G)
    (hh : SpinLocal (inside D q t) H)
    (hop : Separated D o r p s) (hoq : Separated D o r q t) (hpq : Separated D p s q t)
    (ho : surface D z R ⊆ outside D o r) (hp : surface D z R ⊆ outside D p s)
    (hq : surface D z R ⊆ outside D q t)
    (hF : ∀ σ, |predict D o r F σ| ≤ B) (hG : ∀ σ, |predict D p s G σ| ≤ C)
    (hH : ∀ σ, |predict D q t H σ| ≤ M) (σ : ↥D → Bool) :
    |predict D z R (fun τ => F τ * G τ * H τ) σ| ≤ B * C * M := by
  let f := predict D o r F
  let g := predict D p s G
  have lf : SpinLocal (inside D o r) f := predict_local _ _ _ _
  have lg : SpinLocal (inside D p s) g := predict_local _ _ _ _
  have he : predict D z R (fun τ => F τ * G τ * H τ) =
      predict D z R (fun τ => predict D q t H τ * (f τ * g τ)) := by
    simp_rw [mul_assoc]
    rw [predict_insert hf ((hg.mono hop.right).mul (hh.mono hoq.right)) ho]
    simp_rw [mul_left_comm (predict D o r F _) (G _)]
    rw [predict_insert hg ((lf.mono hop.left).mul (hh.mono hpq.right)) hp]
    have hswap (τ) : g τ * (f τ * H τ) = H τ * (f τ * g τ) := by ring
    change predict D z R (fun τ => g τ * (f τ * H τ)) = _
    simp_rw [hswap]
    exact predict_insert hh ((lf.mono hoq.left).mul (lg.mono hpq.left)) hq
  rw [he, mul_comm (B * C)]
  apply predict_le _ σ
  intro τ
  rw [abs_mul, abs_mul]
  exact mul_le_mul (hH τ) (mul_le_mul (hF τ) (hG τ) (abs_nonneg _)
    ((abs_nonneg _).trans (hF τ))) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    ((abs_nonneg _).trans (hH τ))

end UniqueCFT.Lattice.Collision
end
