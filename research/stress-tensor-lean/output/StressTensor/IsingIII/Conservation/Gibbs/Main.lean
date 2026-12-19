module

public import StressTensor.IsingIII.Conservation.Gibbs.State
public import StressTensor.IsingIII.Conservation.LocalConservation
import StressTensor.IsingIII.Conservation.Contact.Periodic

/-! # The relative translation test in any Gibbs state

The argument uses only finite-cylinder DLR and exact conditional
conservation. The state need not be translation invariant.
-/

@[expose] public section
noncomputable section
namespace QFTModel.Ising3D.StatisticalMechanics.LocalConservation

open MeasureTheory

variable {β : ℝ} {ν : ProbabilityMeasure SpinConfiguration} {m : ℕ} {J : Fin 3 → Reading}
  {S V : Finset Site} {G : Reading} {v : Site → ℝ}

private theorem div_reads (hJ : ∀ i, Reads (box m) (J i)) :
    Reads (box (m + 1)) (divergence J) :=
  StressTensor.IsingIII.Conservation.Lattice.reads_divergence (m := m) (J := J) hJ

private theorem response_reads (hJ : ∀ i, Reads (box m) (J i)) (hG : Reads S G)
    (V : Finset Site) (v : Site → ℝ) :
    Reads (S ∪ V.biUnion fun p => (box (m + 1)).image (fun x => p + x)) (response J G V v) := by
  apply hG.mul
  intro σ τ he
  apply Finset.sum_congr rfl
  intro p hp
  apply congrArg (v p * ·)
  apply div_reads hJ
  intro x hx
  exact he _ (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩)

/-- Relative translation has zero response for every local probe in
every Gibbs state at positive inverse temperature. -/
theorem gibbs_relative_translation (hν : IsGibbs β ν) (hβ : 0 < β)
    (hJ : ∀ i, Reads (box m) (J i)) (hc : Contact β m (divergence J))
    (hG : Reads S G) (hv : ∀ p, p ∉ V → v p = 0) (hf : Flat (margin m) S v) :
    (∫ σ, response J G V v σ ∂ν.toMeasure) = 0 := by
  obtain ⟨L, hL⟩ := relative_translation_contact hβ hJ hc hG hv hf
  exact hν.contact (response_reads hJ hG V v) hL

/-- It suffices to test the divergence against the finite exterior
observations of the given Gibbs state. -/
theorem gibbs_relative_translation_of_exterior (hν : IsGibbs β ν) (hβ : 0 < β)
    (hJ : ∀ i, Reads (box m) (J i))
    (hc : ∀ (T : Finset Site) (H : Reading), Disjoint T (box m) → Reads T H →
      (∫ σ, H σ * divergence J σ ∂ν.toMeasure) = 0)
    (hG : Reads S G) (hv : ∀ p, p ∉ V → v p = 0) (hf : Flat (margin m) S v) :
    (∫ σ, response J G V v σ ∂ν.toMeasure) = 0 :=
  gibbs_relative_translation hν hβ hJ ((contact_iff_exterior hν (div_reads hJ)).mpr hc)
    hG hv hf

/-- An arbitrary finite exterior factor can be retained when the probe
and velocity supports lie in a common specified box. -/
theorem gibbs_relative_translation_exterior (hν : IsGibbs β ν) (hβ : 0 < β)
    (hJ : ∀ i, Reads (box m) (J i)) (hc : Contact β m (divergence J)) {K : ℕ}
    (hS : S ⊆ box K) (hV : V ⊆ box K) (hG : Reads S G)
    (hv : ∀ p, p ∉ V → v p = 0) (hf : Flat (margin m) S v)
    {T : Finset Site} {H : Reading} (ht : Disjoint T (box (K + margin m))) (hH : Reads T H) :
    (∫ σ, H σ * response J G V v σ ∂ν.toMeasure) = 0 :=
  (contact_iff_exterior hν (response_reads hJ hG V v)).mp
    (relative_translation_contact_at hβ hJ hc hS hV hG hv hf) T H ht hH

end QFTModel.Ising3D.StatisticalMechanics.LocalConservation
