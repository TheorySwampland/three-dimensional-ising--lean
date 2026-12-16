module

public import UniqueCFT.Lattice.Report.Arc.Far.Uniform
import Mathlib.Tactic.NormNum

/-! Replacing the spatial density by an equivalent representative
does not change the strict fourth-power estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open QFTModel.Ising3D Null Resampling Radial
open scoped TensorProduct

variable {A Y : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] [Fintype Y]
    {b : Null.Base A} {w : Weight} {a : Y} {q : A ⊗[ℝ] Space Y}
    {ℓ : Local A Y →ₗ[A] A} {V W : Local A Y} {R : Module.End A (Local A Y)} {φ ψ : Y → Y}

theorem Fourth.congr (h : Fourth ℓ V) (hℓ : StationaryLaw b w a q R φ ψ ℓ)
    (hq : RegularEnergy w a q) (hv : V - W ∈ extended b w a q) : Fourth ℓ W := by
  intro J l
  have hz : ∀ X ∈ extended b w a q, meanToMark ℓ X = 0 := by
    intro X hX
    simp [meanToMark,hℓ.kill X hX]
  have ht : W - V ∈ extended b w a q := by
    rw [←neg_sub]
    exact (extended b w a q).neg_mem hv
  obtain ⟨d,p,hp⟩ := remainder hℓ.meanContinuous.scalar hz hq (markToMean l) 5
  obtain ⟨C,hC,hc⟩ := hp J _ (finite_extended ht d p)
  have he : Beyond 4 (sample (meanToMark ℓ) (markToMean l) J (W-V)) :=
    Beyond.natural (by norm_num : (4:ℝ) < (5:ℕ)) hC hc
  have hu : (fun z : Site => l (ℓ (prod A Y J (shiftA A Y z W)))) =
      fun z => sample (meanToMark ℓ) (markToMean l) J (W-V) z +
        l (ℓ (prod A Y J (shiftA A Y z V))) := by
    funext z
    simp only [sample,pairAt,markToMean_apply,map_sub,sub_add_cancel]
  rw [hu]
  exact he.add (h J l)

end UniqueCFT.Report.Arc.Far
end
