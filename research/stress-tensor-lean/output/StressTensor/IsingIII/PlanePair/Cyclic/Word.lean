module

public import StressTensor.IsingIII.PlanePair.Cyclic.Main

/-! # Density of bounded words in a short time interval -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.PlanePair

open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.Diamond.Domain.Magnetic

private theorem dense_of_commutant_fix {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (Ω : E) (L : Set (E →L[ℂ] E))
    (hs : ∀ A ∈ L, IsSelfAdjoint A)
    (hc : ∀ P : E →L[ℂ] E, P Ω = Ω → (∀ A ∈ L, Commute P A) → P = 1) :
    Dense (Submodule.span ℂ {x | ∃ w : List (E →L[ℂ] E),
      (∀ A ∈ w, A ∈ L) ∧ x = w.prod Ω} : Set E) := by
  let G := {x | ∃ w : List (E →L[ℂ] E), (∀ A ∈ w, A ∈ L) ∧ x = w.prod Ω}
  let K := (Submodule.span ℂ G).topologicalClosure
  have hk : IsClosed (K : Set E) := Submodule.isClosed_topologicalClosure _
  let _ : CompleteSpace K := hk.completeSpace_coe
  have hg : ∀ x ∈ G, x ∈ K := fun _ hx =>
    (Submodule.span ℂ G).le_topologicalClosure (Submodule.subset_span hx)
  have hΩ : Ω ∈ K := hg Ω ⟨[], by simp, rfl⟩
  have he : K.starProjection = 1 := by
    apply hc _ (Submodule.starProjection_eq_self_iff.mpr hΩ)
    intro A hA
    have hi : K ≤ K.comap A.toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
        (hk.preimage A.continuous)
      rintro _ ⟨w, hw, rfl⟩
      refine hg (A (w.prod Ω)) ⟨A :: w, ?_, rfl⟩
      intro B hB
      rcases List.mem_cons.mp hB with rfl | hb
      · exact hA
      · exact hw B hb
    apply ContinuousLinearMap.ext
    intro x
    change K.starProjection (A x) = A (K.starProjection x)
    apply Submodule.eq_starProjection_of_mem_orthogonal (K := K)
      (show A (K.starProjection x) ∈ K from hi (K.starProjection_apply_mem x))
    rw [← map_sub]
    refine (Submodule.mem_orthogonal _ _).mpr fun y hy => ?_
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      (hs A hA).star_eq]
    exact (Submodule.mem_orthogonal K _).mp (Submodule.sub_starProjection_mem_orthogonal x)
      _ (hi hy)
  intro x
  change x ∈ K
  exact (Submodule.starProjection_eq_self_iff (K := K)).mp
    (congrArg (fun P : E →L[ℂ] E => P x) he)

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ}
    (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))

/-- The allowed times form an open interval about the original plane. -/
def letters (δ : ℝ) : Set (GNS.space R →L[ℂ] GNS.space R) :=
  {A | ∃ (t : ℝ) (u : Plane.trials) (n : ℕ), |t| < δ ∧ A = timeCut M hμ t u n}

/-- Arbitrarily short time windows suffice for density. The empty word
gives the vacuum, and longer words can use different times at each letter. -/
theorem words_dense {δ : ℝ} (hδ : 0 < δ) :
    Dense (Submodule.span ℂ {x | ∃ w : List (GNS.space R →L[ℂ] GNS.space R),
      (∀ A ∈ w, A ∈ letters M hμ δ) ∧ x = w.prod (GNS.vacuum R)} : Set (GNS.space R)) := by
  apply dense_of_commutant_fix
  · rintro _ ⟨t, u, n, _, rfl⟩
    exact timeCut_selfAdjoint M hμ t u n
  · intro P hP hc
    exact cut_cyclic M hμ hδ hP fun t ht u n => hc _ ⟨t, u, n, ht, rfl⟩

end StressTensor.IsingIII.PlanePair
end
