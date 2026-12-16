module

public import UniqueCFT.Model.Loop.StateMark
public import UniqueCFT.Model.Loop.StateMask
public import UniqueCFT.Lattice.Curve.Protect

/-! Select the guard after fixing the aperture. There are only
countably many candidate guards in the moving frame. Their exceptional
sets can be excluded simultaneously, without requiring any continuity
of the chosen finite covers. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Pulse Entropy.Sweep Entropy.Sweep.Curve
open Entropy.Sweep.Curve.LineCut GNS.Spectrum Set Narrow
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {P : ℝ → LineCut} {f : ℝ → ℝ} {l r : ℝ}

theorem Entropy.Sweep.Curve.LineCut.select_state
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M D : Set ℂ → VonNeumannAlgebra H}
    {F : Set (Bool → Set ℂ)} {W : ℝ → (Bool → Set ℂ) → Bool → Set ℂ}
    (hF : F.Countable)
    (hW : ∀ t ∈ Icc l r, ∃ C ∈ F, (∀ i, Region (W t C i)) ∧ (P t).Protect (W t C))
    (hj : ∀ C ∈ F, ∀ s : State, s.Fits → ∀ v : CoverChoice,
      {t ∈ Ioo l r | ¬ MixedExact M D (s.area (P t).gate.inner)
        (v.region (W t C) \ closure (s.area (P t).gate.inner))}.Countable) :
    {t ∈ Ioo l r | ¬ ∃ C, (∀ i, Region (C i)) ∧ (P t).Protect C ∧
      StateFull M D ((P t).gateWith C).inner C}.Countable := by
  let J (C : Bool → Set ℂ) (s : State) (v : CoverChoice) :=
    {t ∈ Ioo l r | ¬ MixedExact M D (s.area (P t).gate.inner)
      (v.region (W t C) \ closure (s.area (P t).gate.inner))}
  have hc : (⋃ C ∈ F, ⋃ s : State, ⋃ _ : s.Fits, ⋃ v : CoverChoice, J C s v).Countable :=
    hF.biUnion fun C h => countable_iUnion fun s => countable_iUnion fun hs =>
      countable_iUnion (hj C h s hs)
  apply hc.mono
  rintro t ⟨ht,hn⟩
  obtain ⟨C,hC,hw,hp⟩ := hW t (Ioo_subset_Icc_self ht)
  by_contra he
  apply hn
  refine ⟨W t C,hw,hp,?_⟩
  intro s hs v
  rw [State.protected]
  exact by_contra fun hf => he (mem_iUnion₂.mpr ⟨C,hC,mem_iUnion₂.mpr
    ⟨s,hs,mem_iUnion.mpr ⟨v,⟨ht,hf⟩⟩⟩⟩)

namespace GNS

variable {ν : CriticalState} {p : NormalizationTest} {ξ : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p ξ μ)
    (hR : IsWightmanReconstruction μ R) {Δ : ℝ}

theorem countable_state (hs : IsScaleCovariant μ Δ) (hlr : l < r)
    (hf : ∀ t ∈ Icc l r, 0 < f t)
    (hv : ∀ t ∈ Icc l r, (P t).Valid)
    (hg : ∀ t ∈ Icc l r, (P t).gate.Regions)
    (hm : ∀ s : State, s.Fits → ∀ x ∈ Icc l r, ∀ y ∈ Icc l r, x < y →
      ∀ z ∈ closure (s.area (P x).gate.inner),
        (f x / f y) • z ∈ interior (closure (s.area (P y).gate.inner))) :
    {t ∈ Ioo l r | ¬ ∃ C, (∀ i, Region (C i)) ∧ (P t).Protect C ∧
      StateFull (planeNet (completedGround hμ hR).net) (diagonal hμ hR)
        ((P t).gateWith C).inner C}.Countable := by
  obtain ⟨F,hF,hR',hP⟩ := exists_protection
  let W (t : ℝ) (C : Bool → Set ℂ) (i : Bool) := (fun z => f t • z) ⁻¹' C i
  apply select_state (W := W) hF
  · intro t ht
    obtain ⟨C,hC,hc⟩ := hP (P t) (hv t ht) _ (hf t ht)
    exact ⟨C,hC,fun i => ⟨(hR' C hC i).isOpen.preimage (by fun_prop),
      hc.bounded i,hc.curve i⟩,hc⟩
  intro C hC s ha v
  simp only [W,CoverChoice.preimage]
  exact countable_surface hμ hR hs hlr hf
    (fun _ ht => s.region ((hv _ ht).bounded (hg _ ht)))
    (hm s ha) (v.regular (hR' _ hC))

end GNS
end UniqueCFT
end
