module

public import UniqueCFT.Lattice.Mixing.Relative
import Mathlib.Tactic.Ring

/-!
# Multiplying the two local gains

For separate cubes the pairing is preserved by prediction from each
enclosing shell. Each centered prediction has a uniform bound obtained
by testing the one-ended estimate on a shell atom. This also applies
when the first test has an additional mirror symmetry.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI.Harnack IsingI.BoxHit
open Filter

lemma average_centered_product {V : Type*} [Fintype V] (J : V → V → ℝ) (g : V → ℝ)
    (F H : (V → Bool) → ℝ) :
    DSS.average J g (fun σ =>
      (F σ - DSS.average J g F) * (H σ - DSS.average J g H)) =
    DSS.average J g (fun σ => F σ * H σ) - DSS.average J g F * DSS.average J g H := by
  simp_rw [mul_sub, sub_mul]
  rw [DSS.average_sub, DSS.average_sub, DSS.average_sub,
    average_mul_scalar, DSS.average_const]
  simp_rw [mul_comm (F _) (DSS.average J g H)]
  rw [average_mul_scalar]
  ring

section Pair

variable (D : Finset Site) (o p : Site) (s t : ℕ)

lemma inside_subset_outside (hsep : s + t ≤ latticeRadius (p - o)) :
    inside D o s ⊆ outside D p t := by
  intro i hi
  have hd := radius_triangle p i.val o
  rw [radius_symm p i.val] at hd
  have hi' := mem_inside.mp hi
  exact mem_outside.mpr (by omega)

lemma average_project_double (hsep : s + t ≤ latticeRadius (p - o))
    (F H : (↥D → Bool) → ℝ) (hf : SpinLocal (inside D o s) F)
    (hh : SpinLocal (inside D p t) H) :
    DSS.average (coupling (graph D)) 0
      (fun σ => project (coupling (graph D)) (surface D o s) F σ *
        project (coupling (graph D)) (surface D p t) H σ) =
    DSS.average (coupling (graph D)) 0 (fun σ => F σ * H σ) := by
  have hsep' : t + s ≤ latticeRadius (o - p) := by
    rw [add_comm, radius_symm o p]
    exact hsep
  have hl := (project_local (coupling (graph D)) (surface D p t) H).mono
    ((surface_subset_inside D p t).trans (inside_subset_outside D p o t s hsep'))
  rw [average_project_inside D o s F _ hf hl]
  simp_rw [mul_comm (F _)]
  exact average_project_inside D p t H F hh (hf.mono (inside_subset_outside D o p s t hsep))

/-- The two one-sided bounds may come from different symmetry channels. -/
theorem covariance_double_of_one (hsep : s + t ≤ latticeRadius (p - o))
    (F H : (↥D → Bool) → ℝ) (lf : SpinLocal (inside D o s) F)
    (lh : SpinLocal (inside D p t) H) {A B : ℝ}
    (hF : ∀ G, SpinLocal (outside D o s) G →
      let J := coupling (graph D)
      |DSS.average J 0 (fun σ => F σ * G σ) - DSS.average J 0 F * DSS.average J 0 G| ≤
        A * DSS.average J 0 (fun σ => |F σ|) * DSS.average J 0 (fun σ => |G σ|))
    (hH : ∀ G, SpinLocal (outside D p t) G →
      let J := coupling (graph D)
      |DSS.average J 0 (fun σ => H σ * G σ) - DSS.average J 0 H * DSS.average J 0 G| ≤
        B * DSS.average J 0 (fun σ => |H σ|) * DSS.average J 0 (fun σ => |G σ|)) :
    let J := coupling (graph D)
    |DSS.average J 0 (fun σ => F σ * H σ) - DSS.average J 0 F * DSS.average J 0 H| ≤
      A * B * DSS.average J 0 (fun σ => |F σ|) * DSS.average J 0 (fun σ => |H σ|) := by
  let J := coupling (graph D)
  have ha := project_gap J (surface D o s) F
    (fun G hg => hF G (hg.mono (surface_subset_outside D o s)))
  have hb := project_gap J (surface D p t) H
    (fun G hg => hH G (hg.mono (surface_subset_outside D p t)))
  have hprod := average_centered_product J 0 (project J (surface D o s) F)
    (project J (surface D p t) H)
  dsimp only [J] at hprod ⊢
  rw [average_project_double D o p s t hsep F H lf lh, average_project, average_project] at hprod
  rw [← hprod, mul_assoc (A * B), mul_mul_mul_comm A B]
  apply average_bounded
  intro σ
  rw [abs_mul]
  exact mul_le_mul (ha σ) (hb σ) (abs_nonneg _) ((abs_nonneg _).trans (ha σ))

end Pair

/-- Arbitrary finite domains, two independently spin-even readings, and
an enclosing radius no larger than half their separation. -/
theorem exists_double_even_relative (ν : CriticalState) :
    ∃ (b : ℕ) (C : ℝ), 2 ≤ b ∧ 0 < C ∧
      ∀ (D : Finset Site) (o p : Site) (r l R : ℕ), 0 < r → 0 < l →
      b * r ≤ R → b * l ≤ R → 2 * R ≤ latticeRadius (p - o) →
      let J := coupling (graph D)
      ∀ F H : (↥D → Bool) → ℝ, SpinLocal (inside D o r) F →
        SpinLocal (inside D p l) H → (∀ σ, F (fun x => !σ x) = F σ) →
        (∀ σ, H (fun x => !σ x) = H σ) →
        |DSS.average J 0 (fun σ => F σ * H σ) - DSS.average J 0 F * DSS.average J 0 H| ≤
          C * (density ν R / density ν r) * (density ν R / density ν l) *
            DSS.average J 0 (fun σ => |F σ|) * DSS.average J 0 (fun σ => |H σ|) := by
  obtain ⟨b, C, hb, hc, h⟩ := exists_even_relative ν
  refine ⟨b, C ^ 2, hb, by positivity, ?_⟩
  intro D o p r l R hr hl hR hL hsep J F H lf lh ef eh
  have h₁ := lf.mono (inside_mono D o r ((Nat.le_mul_of_pos_left r (by omega : 0 < b)).trans hR))
  have h₂ := lh.mono (inside_mono D p l ((Nat.le_mul_of_pos_left l (by omega : 0 < b)).trans hL))
  rw [two_mul] at hsep
  have hpair := covariance_double_of_one D o p R R hsep F H h₁ h₂
    (fun G hg => h D o r R hr hR F G lf hg ef) (fun G hg => h D p l R hl hL H G lh hg eh)
  exact hpair.trans_eq (by dsimp only [J]; ring)

end UniqueCFT.Mixing

end
