module

public import UniqueCFT.Conformal.Spectrum.Horizontal
public import UniqueCFT.Lattice.Planar.Curve
public import UniqueCFT.Lattice.Planar.Physical

/-! Generation and approximate duality pass to plane algebras in the
vacuum representation. The duality hypothesis is on a single buffered
patch at a time. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Completion

open Entropy.Planar Entropy.PulseWord.Algebra Coupling Narrow Set Metric
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (D : Records μ) (e : Space globalGerm μ.toMeasure ≃ₗᵢ[ℂ] H)

theorem generated (hμ : IsSubsequentialScalingLimit ν p a μ) :
    Generated (represent e ∘ D.openNet) where
  mono := (represent_mono e).comp (D.isotone.comp fun _ _ h => interior_mono h)
  generate A T ho ht := by
    rw [Function.comp_apply,D.openNet_eq ho,represent_le]
    apply D.net_le_of_curve (locallyGenerated (ν := ν) hμ) CurveCover.empty
    intro z hz
    obtain ⟨V,hv,hm,he⟩ := ht z hz.1
    obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp hv z hm
    rw [Function.comp_apply,D.openNet_eq hv,represent_le] at he
    exact ⟨r,hr,(D.isotone hs).trans he⟩

def PatchDual (D : Records μ) : Prop :=
  ∀ (u : Patch) {A : Set ℂ}, closure A ⊆ u.core →
    (D.net (closure A)ᶜ).commutant ≤ D.system.stage u

theorem diskDual (hd : PatchDual D) : DiskDual (represent e ∘ D.openNet) := by
  intro z r R hr hrR
  obtain ⟨u,hu,hk⟩ := Patch.covers_compact isOpen_ball (nonempty_ball.mpr (hr.trans hrR))
    (closedBall_subset_ball (x := z) hrR) (isCompact_closedBall z r)
  have he := hd u (A := closedBall z r) (by rwa [isClosed_closedBall.closure_eq])
  rw [isClosed_closedBall.closure_eq] at he
  rw [Function.comp_apply,D.openNet_eq isClosed_closedBall.isOpen_compl,represent_commutant,
    Function.comp_apply,D.openNet_eq isOpen_ball]
  exact represent_mono e (he.trans (D.system.stage_le (i := u) hu))

end UniqueCFT.GNS.Spectrum.Completion
end
