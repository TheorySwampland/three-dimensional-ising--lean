module

public import StressTensor.IsingIII.Covariance.Template.Block.Gibbs
public import StressTensor.IsingIII.Fluctuation.Interval

/-! Simultaneous realization of all active blocks in sufficiently large
free cubes. The set of moves has fixed size as the ambient volume grows. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Template.Block

open QFTModel.Ising3D
open Filter
open StressTensor.IsingIII.Fluctuation
  (Blocks boxToggle mass_pos sum_mass boxToggle_invol extend_boxToggle)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (freeBoxMass extendBoxConfig eventually_subset_box)

variable {R : ℕ} {X : SpinConfiguration → ℝ} {s : Finset Site} {d : ℝ}

theorem eventual_blocks (β : ℝ) (hX : LocalIncrement R X)
    (hs : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → apart R x y) (h : ∀ x ∈ s, Active R X d x) :
    ∀ᶠ r : ℕ in atTop, ∃ T : ↥s → Move R → BoxConfig r → BoxConfig r,
      Blocks (freeBoxMass (r := r) β) (fun σ => X (extendBoxConfig σ)) T (ratioBound R β) d := by
  have hsep {i j : ↥s} (hij : i ≠ j) : apart R i.val j.val :=
    hs i.val i.property j.val j.property (fun he => hij (Subtype.ext he))
  have he : ∀ᶠ r : ℕ in atTop, ∀ i : ↥s, ∀ k : Move R, moveAt i.val k ⊆ box r :=
    eventually_all.mpr fun i => eventually_all.mpr fun k => eventually_subset_box (moveAt i.val k)
  filter_upwards [he] with r hr
  refine ⟨fun i k => boxToggle (moveAt i.val k), mass_pos β, sum_mass β r,
    fun i k => boxToggle_invol _, fun i k => ratio_le β (moveAt_inside i.val k),
    fun i j hij k l => ratio_fixed β (hsep hij) (moveAt_inside i.val k) (moveAt_inside j.val l),
    ?_, ?_⟩
  · intro i j hij k l σ
    erw [extend_boxToggle (hr i k), extend_boxToggle (hr j l), extend_boxToggle (hr i k)]
    exact hX (hsep hij) (moveAt_inside i.val k) (moveAt_inside j.val l) _
  · intro i σ
    obtain ⟨S, hS, hg⟩ := h i.val i.property (extendBoxConfig σ)
    obtain ⟨k, rfl⟩ := hS.exists_move
    refine ⟨k, ?_⟩
    erw [extend_boxToggle (hr i k)]
    exact hg

end StressTensor.IsingIII.Covariance.Template.Block
end
