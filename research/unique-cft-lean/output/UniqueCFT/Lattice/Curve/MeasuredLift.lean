module

public import UniqueCFT.Lattice.Curve.MeasuredOuter
public import UniqueCFT.Lattice.Planar.Mixed.Net
public import UniqueCFT.Lattice.Planar.Physical
public import UniqueCFT.Entropy.Contact.Transfer

/-! Enlarging the continuum algebras preserves all upper tests.
A measured patch can be localized against an exterior mixed algebra
even where the two classical records overlap. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.ContactTransfer

open Entropy Entropy.Sweep Entropy.Sweep.Curve Filter MeasureTheory Set
open Kosaki Mutual PulseWord.Algebra Planar QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {N : ℕ → ℝ} {A L B R P V : Set ℂ}
    {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {Ω : H} {M D M' D' : VonNeumannAlgebra H}

theorem MeasuredOuter.mono (h : MeasuredOuter ν N A L B R Ω M D) (hΩ : ‖Ω‖ = 1)
    (hm : M ≤ M') (hd : D ≤ D') :
    MeasuredOuter ν N A L B R Ω M' D' := by
  intro ω hω ha hb ht t hp X hX ε hε
  filter_upwards [h ω hω ha hb ht t hp X hX ε hε] with n hn
  exact hn.trans (add_le_add (resolvent_mono hΩ hm hd hp) le_rfl)

theorem MeasuredOuter.transport (h : MeasuredOuter ν N A L B R Ω M D) (hΩ : ‖Ω‖ = 1)
    (e : H ≃ₗᵢ[ℂ] K) :
    MeasuredOuter ν N A L B R (e Ω) (represent e M) (represent e D) := by
  intro ω hω ha hb ht t hp
  rw [resolvent_represent e hΩ M D hp]
  exact h ω hω ha hb ht t hp

variable {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

theorem patch_net (D : Records μ) (hμ : IsSubsequentialScalingLimit ν p a μ)
    (u : Planar.Patch) (ho : IsOpen V) (hi : u.window ⊆ V) :
    D.mixed u.core u.window ≤ D.net V :=
  PulseWord.Algebra.join_le.mpr ⟨D.isotone (u.inside.trans hi),
    D.diagonal_le hμ ho u.window_cover (interior_subset.trans hi)⟩

theorem patch_commutant (D : Records μ) (hμ : IsSubsequentialScalingLimit ν p a μ)
    (u : Planar.Patch) (hc : Disjoint u.core P) (hw : Disjoint u.window V) :
    D.mixed u.core u.window ≤ (D.mixed V P).commutant :=
  (((D.local_of_limit (ν := ν) hμ).locality (hw.mono_left u.inside)).join_right
    (D.diagonal_local hc)).join_left
    ((D.diagonal_local hw.symm).symm.join_right (diagonal_apart _ _ _))

theorem measuredMean_empty (ν : ProbabilityMeasure (Sweep.Site → Bool)) (t : ℝ) (B R : Set ℂ) :
    measuredMean ν t ∅ ∅ B R = 0 ∧ measuredMean ν t B R ∅ ∅ = 0 := by
  have hz : mixedEntropy ν ∅ ∅ = 0 := by
    rw [mixedEntropy,Pinned.regionProfile_empty,add_zero,recordEntropy,Pinned.entropy_diagonal]
    simp
  simp [measuredMean,measuredSample,sites_scaled_empty,mixedInfo,hz]

end UniqueCFT.ContactTransfer
end
