module

public import StressTensor.IsingIII.Covariance.Template.Virial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The difference between a reading and its spatial inverse is a sum of
three coordinate-mirror odd readings. Inversion therefore supplies one
additional power on a translation difference. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Template.Divergence

open QFTModel.Ising3D
open UniqueCFT.Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit (reflectSite reflectSite_apply)

variable {S : Finset Site} {G : SpinConfiguration → ℝ}

private def mirror (i : Fin 3) (G : SpinConfiguration → ℝ) (σ : SpinConfiguration) :=
  G (σ ∘ siteReflection 0 i)

private theorem mirror_local (i : Fin 3) (lg : SpinLocal S G) :
    SpinLocal (S.image (siteReflection 0 i)) (mirror i G) :=
  fun _ _ h => lg _ _ fun _ hx => h _ (Finset.mem_image_of_mem _ hx)

private theorem mirror_even (i : Fin 3) (eg : ∀ σ, G (fun x => !(σ x)) = G σ)
    (σ : SpinConfiguration) : mirror i G (fun x => !(σ x)) = mirror i G σ :=
  eg (σ ∘ siteReflection 0 i)

private theorem mirror_diff (i : Fin 3) (lg : SpinLocal S G)
    (eg : ∀ σ, G (fun x => !(σ x)) = G σ) :
    Virial.Order 1 (fun σ => mirror i G σ - G σ) := by
  refine .atom (S := S.image (siteReflection 0 i) ∪ S) ?_ ?_ (.inr ⟨rfl, i, ?_⟩)
  · exact fun σ τ h => congrArg₂ (· - ·)
      (((mirror_local i lg).mono Finset.subset_union_left) σ τ h)
      ((lg.mono Finset.subset_union_right) σ τ h)
  · exact fun σ => congrArg₂ (· - ·) (mirror_even i eg σ) (eg σ)
  intro σ
  have he : (σ ∘ siteReflection 0 i) ∘ siteReflection 0 i = σ := by
    funext x
    simp only [Function.comp_apply, siteReflection, sub_zero, add_zero]
    exact congrArg σ ((reflectSite i).left_inv x)
  simp only [mirror, he, neg_sub]

/-- Resolve central inversion into three coordinate mirrors. Each summand
is odd in the mirror that produces it. -/
theorem inversion_diff (lg : SpinLocal S G) (eg : ∀ σ, G (fun x => !(σ x)) = G σ) :
    Virial.Order 1 (fun σ => G (fun x => σ (-x)) - G σ) := by
  have h₀ := mirror_diff 0 lg eg
  have h₁ := mirror_diff 1 (mirror_local 0 lg) (mirror_even 0 eg)
  have h₂ := mirror_diff 2 (mirror_local 1 (mirror_local 0 lg))
    (mirror_even 1 (mirror_even 0 eg))
  have he (σ : SpinConfiguration) :
      mirror 2 (mirror 1 (mirror 0 G)) σ = G (fun x => σ (-x)) := by
    apply congrArg G
    funext x
    apply congrArg σ
    funext i
    fin_cases i <;> simp [siteReflection, reflectSite_apply]
  simpa only [sub_add_sub_cancel, he] using h₂.add (h₁.add h₀)

/-- The sum of a lattice difference and its inverted copy splits into
a second difference and a first difference of an inversion-odd reading. -/
theorem symmetric_difference (d : Site) (lg : SpinLocal S G)
    (eg : ∀ σ, G (fun x => !(σ x)) = G σ) :
    Virial.Order 2 (fun σ => (shiftReading d G σ - G σ) +
      (shiftReading d G (fun x => σ (-x)) - G (fun x => σ (-x)))) := by
  have h₀ : Virial.Order 0 G := .atom lg eg (.inl rfl)
  have h := ((inversion_diff lg eg).diff (-d)).sub ((h₀.diff d).diff (-d))
  refine Eq.mp (congrArg (Virial.Order 2) (funext fun σ => ?_)) h
  simp only [shiftReading, neg_add, add_neg_cancel_right]
  ring

end StressTensor.IsingIII.Covariance.Template.Divergence
end
