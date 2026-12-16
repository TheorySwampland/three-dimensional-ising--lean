module

public import UniqueCFT.Lattice.Report.Arc.Project
public import UniqueCFT.Lattice.Report.Arc.FiniteScore
public import UniqueCFT.Lattice.Report.Arc.Covariance

/-! Finite-volume response identity for the actual weighted posterior.
Only the coarse report probabilities and the fine assignment vary.
The argument derivative is subtracted on the left. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Radial
open scoped TensorProduct Classical

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    {Y : Type} [Fintype Y] {n : ℕ} {b : Base A}

namespace Posterior

variable (c : Base B) (D : Differential A B) (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y)
    (T : Reading b n Y) (j : ℕ) (x e : Site → Y) (z : Resampling.Word Y (size n j))

open Instrument (overwrite)

def pairing (f : (Site → Y) → A) : (Resampling.Word Y (size n j) → A) →ₗ[A] A :=
  covariance (mass w a q T j x e) (fun v => f (overwrite (box (size n j)) e v))

theorem pairing_const (f : (Site → Y) → A) (r : A) :
    pairing w a q T j x e f (fun _ => r) = 0 :=
  covariance_const (mass_total w a q T j x e) _ r

theorem pairing_apply (f g : (Site → Y) → A) :
    pairing w a q T j x e f (fun v => g (overwrite (box (size n j)) e v)) =
      expect w a q T j x e (fun y => f y * g y) -
      expect w a q T j x e f * expect w a q T j x e g := covariance_apply _ _ _

theorem dot_expect (f : (Site → Y) → A) :
    D.dot (expect w a q T j x e f) -
      expect w a (D.project.toLinearMap.rTensor _ q) (T.project c D.project) j x e (D.dot ∘ f) =
    pairing w a (D.project.toLinearMap.rTensor _ q) (T.project c D.project) j x e
      (D.project ∘ f) (jointScore c D w a q T j x e) := by
  have h := D.dot_covariance (mass w a q T j x e)
    (fun v => f (overwrite (box (size n j)) e v)) (jointScore c D w a q T j x e)
    (dot_posterior c D w a q T j x e)
  simp only [project_mass c D.project] at h
  exact h

theorem dot_split (f : (Site → Y) → A) :
    let q₀ := D.project.toLinearMap.rTensor _ q
    let T₀ := T.project c D.project
    let H := pairing w a q₀ T₀ j x e (D.project ∘ f)
    D.dot (expect w a q T j x e f) - expect w a q₀ T₀ j x e (D.dot ∘ f) =
      H (Resampling.energy w a (D.dot.rTensor _ q) (size n j) e) +
        ∑ i ∈ box j, H (fun v => reportScore c D a T j x v i) := by
  intro q₀ T₀ H
  have he : jointScore c D w a q T j x e =
      Resampling.energy w a (D.dot.rTensor _ q) (size n j) e +
        ∑ i ∈ box j, (fun v => reportScore c D a T j x v i) := by
    funext v
    rw [Pi.add_apply,Finset.sum_apply]
    rfl
  rw [dot_expect c D,he,map_add,map_sum]

end Posterior

end UniqueCFT.Report.Arc
end
