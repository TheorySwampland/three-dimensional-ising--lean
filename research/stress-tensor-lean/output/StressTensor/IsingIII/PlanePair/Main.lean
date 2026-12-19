module

public import StressTensor.IsingIII.PlanePair.Strip
public import StressTensor.IsingIII.Generation.Parity.Cut

/-! # Separated plane pairs generate all even magnetic vectors -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.PlanePair

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped InnerProductSpace Topology ComplexConjugate

open UniqueCFT.Diamond.Domain.Magnetic
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open Generation.Parity

private theorem even_of_dense_words {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (L : Set (E →L[ℂ] E)) (Ω : E) (Γ : E ≃ₗᵢ[ℂ] E) (P : E →L[ℂ] E)
    (hd : Dense (Submodule.span ℂ {x | ∃ w : List (E →L[ℂ] E),
      (∀ A ∈ w, A ∈ L) ∧ x = w.prod Ω} : Set E))
    (hv : Γ Ω = Ω) (ho : ∀ A ∈ L, ∀ x, Γ (A x) = -A (Γ x))
    (he : ∀ w : List (E →L[ℂ] E), (∀ A ∈ w, A ∈ L) → Even w.length →
      P (w.prod Ω) = w.prod Ω)
    {x : E} (hx : Γ x = x) : P x = x := by
  have hw (w : List (E →L[ℂ] E)) (hh : ∀ A ∈ w, A ∈ L) :
      Γ (w.prod Ω) = (-1 : ℂ)^w.length • w.prod Ω := by
    induction w with
    | nil => simpa only [List.length_nil, List.prod_nil, one_apply_eq_self, pow_zero, one_smul] using hv
    | cons A w ih =>
      rw [List.prod_cons, mul_apply_eq_comp, ho A (hh _ List.mem_cons_self),
        ih (fun B hB => hh B (List.mem_cons_of_mem _ hB)),
        map_smul, List.length_cons, pow_succ', mul_smul, neg_one_smul]
  let T := (1 : E →L[ℂ] E) + Γ.toContinuousLinearEquiv.toContinuousLinearMap
  have hT (y : E) : T y = y + Γ y := rfl
  have heq : P.comp T = T := by
    apply ContinuousLinearMap.ext
    intro y
    apply hd.induction (P := fun z => P.comp T z = T z) ?_
      (isClosed_eq (P.comp T).continuous T.continuous) y
    intro z hz
    induction hz using Submodule.span_induction with
    | zero => rw [map_zero, map_zero]
    | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
    | smul c a _ ha => rw [map_smul, map_smul, ha]
    | mem z hz =>
      obtain ⟨w,hl,rfl⟩ := hz
      rw [ContinuousLinearMap.comp_apply, hT, hw w hl]
      rcases Nat.even_or_odd w.length with hh|hh
      · rw [hh.neg_one_pow, one_smul, map_add, he w hl hh]
      rw [hh.neg_one_pow, neg_one_smul, add_neg_cancel, map_zero]
  have h := DFunLike.congr_fun heq x
  rw [ContinuousLinearMap.comp_apply, hT, hx, ← two_smul ℂ, map_smul] at h
  exact smul_right_injective E (two_ne_zero : (2 : ℂ) ≠ 0) h

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {p : NormalizationTest} {a : ℕ → ℝ}

/-- Fixing the vacuum and commuting with separated equal-time pairs
forces the identity on the entire even magnetic space. -/
theorem fixes_even (h : IsMagneticCFTLimit ν z μ R Δ)
    (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    {P : GNS.space R →L[ℂ] GNS.space R}
    (hv : P (GNS.vacuum R) = GNS.vacuum R)
    (ht : ∀ t, Commute P ((Edge.clock R).U t))
    (hc : CommutesSeparated M hμ P)
    {x : GNS.space R} (hx : flip h x = x) : P x = x := by
  obtain ⟨δ,hδ,hw⟩ := hc.even_words M hμ hv ht
  refine even_of_dense_words (letters M hμ δ) (GNS.vacuum R) (flip h) P
    (words_dense M hμ hδ) (flip_vacuum h) ?_ hw hx
  rintro _ ⟨t,u,n,_,rfl⟩
  exact flip_timeCut h M hμ t u n

end StressTensor.IsingIII.PlanePair
