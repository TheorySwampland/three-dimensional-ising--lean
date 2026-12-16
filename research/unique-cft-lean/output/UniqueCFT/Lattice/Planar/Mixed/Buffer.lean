module

public import UniqueCFT.Lattice.Planar.Mixed.Entry
public import UniqueCFT.Lattice.Planar.Mixed.Scalar

/-! Mixed duality across a positive buffer. The two quantum regions
may meet the classical region along their entire boundary. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Records

open Coupling Narrow Set PulseWord.Algebra
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {μ : FieldLaw} {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    (D : Records μ) (hμ : IsSubsequentialScalingLimit ν p a μ)
    {U W V U' W' V' : Set ℂ} (h : PlanePartition U W V) (h' : PlanePartition U' W' V')

include hμ h h'

theorem mixed_mono_partition (hu : U ⊆ U') (hv : V' ⊆ V) :
    D.mixed U W ≤ D.mixed U' W' := by
  have he : W ⊆ V'ᶜ := disjoint_left.mp (h.center_right.mono_right hv)
  exact join_le.mpr ⟨(D.isotone hu).trans (le_join_left _ _),
    (diagonal_mono μ he).trans (D.diagonal_complement hμ h')⟩

theorem mixed_buffer_left (hb : Bornology.IsBounded U) (hu : U ⊆ U') (hv : V' ⊆ V)
    (hs : Disjoint (closure U) (closure V')) :
    (D.mixed V W).commutant ≤ D.mixed U' W' := by
  rcases U.eq_empty_or_nonempty with h0 | h0
  · subst U
    exact (D.mixed_empty (ν := ν) hμ h).trans
      ((diagonal_mono μ (compl_subset_compl.mpr hv)).trans (D.diagonal_complement hμ h'))
  have he : closure U ⊆ (closure V')ᶜ := disjoint_left.mp hs
  obtain ⟨u,hu',huw⟩ := Patch.with_core h.left h0 hb h.left_curve isClosed_closure.isOpen_compl he
  have hwin : u.window ⊆ V'ᶜ := subset_closure.trans (huw.trans (compl_subset_compl.mpr subset_closure))
  intro T hT
  exact D.stage_mixed hμ h' u (hu'.subset.trans hu) hwin
    (D.mixed_stage hμ h hT hu'.symm.subset hwin hv h'.right h'.right_curve)

theorem mixed_buffer (hb : Bornology.IsBounded U ∨ Bornology.IsBounded V')
    (hu : U ⊆ U') (hv : V' ⊆ V) (hs : Disjoint (closure U) (closure V')) :
    (D.mixed V W).commutant ≤ D.mixed U' W' := by
  rcases hb with hb | hb
  · exact D.mixed_buffer_left hμ h h' hb hu hv hs
  · have hh := anti (D.mixed_buffer_left hμ h'.swap h.swap hb hv hu hs.symm)
    rwa [VonNeumannAlgebra.commutant_commutant] at hh

omit h' in
theorem mixed_separated (hb : Bornology.IsBounded U ∨ Bornology.IsBounded V)
    (hs : Disjoint (closure U) (closure V)) :
    (D.mixed V W).commutant = D.mixed U W :=
  le_antisymm (D.mixed_buffer hμ h h hb Subset.rfl Subset.rfl hs)
    (D.mixed_local (ν := ν) hμ h)

end UniqueCFT.Entropy.Planar.Records
end
