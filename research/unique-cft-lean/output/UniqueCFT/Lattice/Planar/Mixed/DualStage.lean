module

public import UniqueCFT.Lattice.Planar.Mixed.Entry
public import UniqueCFT.Lattice.Planar.Mixed.Puncture
public import UniqueCFT.Lattice.Planar.Mixed.Partition
public import UniqueCFT.Lattice.Planar.Mixed.Stage

/-! The upper transfer algebra is a corrected stage. To test it one
uses quantum operations outside the full measurement and classical
multiplication outside its quantum core. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Records

open Coupling Set PulseWord.Algebra
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {μ : FieldLaw} {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}

theorem dual_mixed_stage (D : Records μ) (hμ : IsSubsequentialScalingLimit ν p a μ)
    (u : Patch) {A : Set ℂ} (hA : closure A ⊆ u.window) :
    (D.mixed (closure A)ᶜ (closure u.core)ᶜ).commutant ≤ D.system.stage u := by
  have h := PlanePartition.patch u
  have he : diagonal μ (closure u.window) ≤ diagonal μ u.window := by
    apply diagonal_le_of_curve hμ (u.window_cover.mono frontier_closure_subset) u.window_cover
    intro z hz
    exact by_contra fun hn => hz.2 ⟨interior_subset hz.1,hn⟩
  have hm := D.mixed_mono (compl_subset_compl.mpr (hA.trans subset_closure))
    (show u.window \ closure u.core ⊆ (closure u.core)ᶜ from fun _ hz => hz.2)
  intro T hT
  have hwin : u.window ⊆ (closure u.window)ᶜᶜ := by rw [compl_compl]; exact subset_closure
  have hx := D.mixed_stage hμ h (anti hm hT) (u := u) Subset.rfl hwin
    Subset.rfl h.right h.right_curve
  rw [compl_compl] at hx
  have hl : (D.correction u).stage (localGerm (closure u.window)) ≤ D.system.stage u := by
    refine (D.correction u).stage_le.mpr ⟨(D.correction u).mem_stage,?_⟩
    intro x hX
    have hd : diagonal μ u.window ≤ D.system.stage u :=
      algebra_le.mpr fun _ hy => (D.correction u).reading_mem hy
    exact hd (he (reading_diagonal _ hX))
  exact hl hx

end UniqueCFT.Entropy.Planar.Records
end
