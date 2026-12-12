module

public import PositiveFourth.Comparison
import NonzeroQFT.InsertionOSEndpointEnvelope
import Mathlib.Order.Filter.Bases.Finite

/-! Turn B's separated witness into four nonnegative compact tests. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter OsterwalderSchraderAxiom
open scoped Topology Function

/-- The sign and support requirements of the separated witness in the
last sentence of the field theorem. -/
def NegativeSeparatedFourth (μ : FieldLaw) : Prop :=
  ∃ g : Fin 4 → RealTest, (∀ i x, 0 ≤ g i x) ∧
    (∀ i, HasCompactSupport (g i : Point 2 → ℝ)) ∧
    Pairwise (fun i j => Disjoint (tsupport (g i : Point 2 → ℝ))
      (tsupport (g j : Point 2 → ℝ))) ∧ connectedMoment μ g < 0

theorem NegativeSeparatedFourth.hasSeparatedConnectedMoment {μ : FieldLaw}
    (h : NegativeSeparatedFourth μ) : HasSeparatedConnectedMoment μ := by
  obtain ⟨g, _, _, hd, hn⟩ := h
  exact ⟨4, g, by decide, hd, hn.ne⟩

/-- Choose disjoint open neighborhoods of the closed supports before
taking smooth majorants. Absolute values themselves need not be smooth. -/
theorem FourthTangent.negativeSeparatedFourth {ν : CriticalState} {N : ℕ → ℕ}
    {μ : FieldLaw} (h : FourthTangent ν N μ) : NegativeSeparatedFourth μ := by
  obtain ⟨g, hc, hd, hne⟩ := h.separated
  let K (i : Fin 4) := tsupport (g i : Point 2 → ℝ)
  have hn : Pairwise (Disjoint on fun i => 𝓝ˢ (K i)) :=
    fun i j hij => disjoint_nhdsSet_nhdsSet (isClosed_tsupport _) (isClosed_tsupport _)
      (hd hij)
  obtain ⟨U, hU, hdis⟩ := hn.exists_mem_filter_basis_of_disjoint fun i =>
    hasBasis_nhdsSet (K i)
  choose f hfc hsub hdom using fun i =>
    InsertionOS.exists_compact_envelope (g i) (hc i) (hU i).1 (hU i).2
  refine ⟨f, fun i x => (abs_nonneg _).trans (hdom i x), hfc,
    fun i j hij => (hdis hij).mono (hsub i) (hsub j), ?_⟩
  have hle := h.moments.abs_fourthDeficit_le h.tangent.1.1 hdom
  rw [fourthDeficit_eq_neg_connected μ h.qft.2.1,
    fourthDeficit_eq_neg_connected μ h.qft.2.1, abs_neg] at hle
  exact neg_pos.mp ((abs_pos.mpr hne).trans_le hle)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
