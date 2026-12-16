module

public import UniqueCFT.Lattice.Strip.Window.Open
public import UniqueCFT.Lattice.Strip.Window.Interior.Actual

/-! There is no need to replace the original sequence by a single
coupling subsequence in statements about the trials. The tests are
cofinal by definition, so a coupling can be chosen afresh inside
each proposed subsequence. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Planar Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Coupling (globalGerm)

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {P : ℕ → Pair} {A B : VonNeumannAlgebra H}

theorem Recovers.of_extractions (h : ∀ φ : ℕ → ℕ, StrictMono φ →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Recovers (P ∘ φ ∘ ψ) Ω A B) :
    Recovers P Ω A B := by
  intro φ hφ b
  obtain ⟨ψ,hψ,hi⟩ := h φ hφ
  obtain ⟨k,m,hk,hm,ht⟩ := hi id strictMono_id (b ∘ ψ)
  exact ⟨ψ ∘ k,m,hψ.comp hk,hm,ht⟩

theorem Locates.of_extractions (h : ∀ φ : ℕ → ℕ, StrictMono φ →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Locates (P ∘ φ ∘ ψ) Ω A B) :
    Locates P Ω A B := by
  intro φ hφ b
  obtain ⟨ψ,hψ,hi⟩ := h φ hφ
  obtain ⟨k,m,hk,hm,ht⟩ := hi id strictMono_id (b ∘ ψ)
  exact ⟨ψ ∘ k,m,hψ.comp hk,hm,ht⟩

end

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (h : IsSubsequentialScalingLimit ν p a μ)
    (D : Records μ)

theorem realization_in (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (h : IsSubsequentialScalingLimit ν p a μ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Nonempty
      (UniqueCFT.Transfer.Realization ν p (a ∘ φ ∘ ψ) μ) :=
  UniqueCFT.Transfer.exists_realization (a := a ∘ φ)
    ⟨⟨fun _ => h.1.1 _,h.1.2.comp hφ.tendsto_atTop⟩,h.2.comp hφ.tendsto_atTop⟩

include h

theorem Interior.recovers_of_limit (P : ℕ → Pair) {U W : Set ℂ} (hd : Disjoint U W)
    (hu : Germ.Contains a (fun n => (P n).first) U)
    (hw : Germ.Contains a (fun n => (P n).second) W) :
    Recovers P (vacuum globalGerm μ.toMeasure) (D.net U) (D.net W) := by
  apply Recovers.of_extractions
  intro φ hφ
  obtain ⟨ψ,hψ,⟨x⟩⟩ := realization_in φ hφ h
  exact ⟨ψ,hψ,Interior.recovers x D _ hd (hu.comp (hφ.comp hψ).tendsto_atTop)
    (hw.comp (hφ.comp hψ).tendsto_atTop)⟩

theorem PatchLocalization.of_realizations
    (ho : ∀ k : ℕ → ℕ, StrictMono k →
      ∀ x : UniqueCFT.Transfer.Realization ν p (a ∘ k) μ,
        PatchLocalization (a ∘ k) (vacuum globalGerm μ.toMeasure) (Records.ofRealization x).net) :
    PatchLocalization a (vacuum globalGerm μ.toMeasure) D.net := by
  intro P i j hd U V hu hv hi hj hp hq
  apply Locates.of_extractions
  intro φ hφ
  obtain ⟨ψ,hψ,⟨x⟩⟩ := realization_in φ hφ h
  have ht := ho _ (hφ.comp hψ) x
  rw [D.unique_of_limit (ν := ν) h (Records.ofRealization x)]
  exact ⟨ψ,hψ,ht _ i j hd U V hu hv hi hj (hp.comp (hφ.comp hψ).tendsto_atTop)
    (hq.comp (hφ.comp hψ).tendsto_atTop)⟩

end UniqueCFT.StripWindow
end
