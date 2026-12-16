module

public import UniqueCFT.Lattice.Report.Insertion.Posterior
public import UniqueCFT.Lattice.Report.Projection.Linear

/-! Commuting finitely many signed insertions with the radial
translation bracket. Each insertion may have its own decay constant. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Projection

open QFTModel.Ising3D Radial
open scoped Classical

theorem ratio_weight (w : Weight) (hw : w.value^8*(3/4)<1) :
    w.value^2*ratio < 1 := by
  by_contra! h
  have hp := one_le_pow₀ (n := 4) h
  unfold ratio at hp
  linarith only [hw,hp]

variable {I A : Type} [Fintype A] {w : Weight} {r : ℝ}

theorem bracket_sum (a : A) (hr : 0 < r) (hr' : r < 1) (hw : w.value^2*r < 1)
    (v : I → (Site → A) → ℝ) (hv : ∀ i, ∃ C, Decay r C (v i)) (S : Finset I) :
    (∃ C, Decay r C (∑ i ∈ S, v i)) ∧
      bracket w a (∑ i ∈ S, v i) = ∑ i ∈ S, bracket w a (v i) := by
  induction S using Finset.induction_on with
  | empty =>
    have h₀ : Decay r 0 (0 : (Site → A) → ℝ) :=
      ⟨hr,hr',le_rfl,by simp,by simp⟩
    rw [Finset.sum_empty,Finset.sum_empty]
    refine ⟨⟨_,h₀⟩,?_⟩
    simpa only [zero_smul] using h₀.bracket_smul hw a 0
  | @insert i S hi ih =>
    obtain ⟨C,hC⟩ := hv i
    obtain ⟨⟨B,hB⟩,he⟩ := ih
    rw [Finset.sum_insert hi,Finset.sum_insert hi,hC.bracket_add hB hw a,he]
    exact ⟨⟨_,hC.add hB⟩,rfl⟩

end UniqueCFT.Report.Projection
end
