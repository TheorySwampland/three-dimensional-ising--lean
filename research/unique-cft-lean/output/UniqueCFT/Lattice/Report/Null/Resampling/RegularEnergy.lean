module

public import UniqueCFT.Lattice.Report.Null.Resampling.Compatibility
public import UniqueCFT.Lattice.Report.Projection.Bracket

/-! A one-letter test for compatibility at every translated box.
The local field corresponding to the updated site is evaluated
after recentering at that site. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Resampling

open QFTModel.Ising3D Radial Instrument
open Allowed (evaluation)
open scoped Classical TensorProduct

variable {A Y : Type} [CommRing A] [Algebra ℝ A] [Fintype Y]

def Consistent (w : Weight) (a : Y) (v : Space Y) : Prop :=
  ∀ ⦃k : ℕ⦄ (x : Site → Y) (z : Word Y k) (d : ↥(box k)) (c : Y),
    score w x (Function.update z d c) (fun _ => a) v - score w x z (fun _ => a) v =
      read w (evaluation d.val (overwrite (box k) x z) c) v -
        read w (evaluation d.val (overwrite (box k) x z) (z d)) v

def RegularEnergy (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y) : Prop :=
  ∀ l : A →ₗ[ℝ] ℝ, Consistent w a (coefficient l q)

omit [Fintype Y] in
theorem overwrite_update {S : Finset Site} (x : Site → Y) (z : ↥S → Y) (d : ↥S) (c : Y) :
    overwrite S x (Function.update z d c) = Function.update (overwrite S x z) d.val c := by
  funext t
  by_cases ht : t = d.val
  · subst t
    rw [overwrite_val,Function.update_self,Function.update_self]
  rw [Function.update_of_ne ht]
  by_cases hu : t ∈ S
  · have hn : (⟨t,hu⟩ : ↥S) ≠ d := fun he => ht (congrArg Subtype.val he)
    simp [overwrite,hu,hn]
  simp [overwrite,hu]

end UniqueCFT.Report.Null.Resampling
end
