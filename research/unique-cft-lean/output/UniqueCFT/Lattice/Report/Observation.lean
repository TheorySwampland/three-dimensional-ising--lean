module

public import UniqueCFT.Lattice.Report.QuantizeField
public import UniqueCFT.Lattice.Report.Recipe
import Mathlib.Tactic.Linarith

/-! From a signed Gaussian comparison in a separating annulus to
a fixed finite magnetic observation with small marginal discrepancy. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory QFTModel.Ising3D Filter
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
  {s t u : ℝ → Finset Site} {C : ℝ}

/-- The auxiliary surface separates the whole observed side u from the
far record t. The signed estimate tests s against this surface only. -/
def MagneticGap {I : Type} [Fintype I] (ν : CriticalState) (p : NormalizationTest)
    (s t u : Finset Site) (C ε a : ℝ) (W : TemperedField → EuclideanSpace ℝ I) : Prop :=
  s ⊆ u ∧ Transfer.Reads u (W ∘ normalizedMagnetization ν p a) ∧
    ∃ (H : Finset Site) (S : SpinConfiguration → EuclideanSpace ℝ I),
      Transfer.Reads u S ∧ Transfer.ReportGap ν (u ∪ H) s H S ε ∧
      (∫ σ, ‖S σ - W (normalizedMagnetization ν p a σ)‖ ∂ν.val.toMeasure) ≤ ε ∧
      Entropy.Transfer.Separates ν.val u H t ∧
      Mixing.CrossRatioBound (Entropy.Transfer.pair ν.val H t) C

/-- The same finite observation rule is used for every lattice mesh in
a neighborhood of the prescribed field. -/
theorem observes_of_gap {R : ℝ} (hc : 0 < C)
    (h : ∀ ε > 0, ∃ (I : Type) (_ : Fintype I)
      (W : TemperedField → EuclideanSpace ℝ I), Continuous W ∧ WindowVector R W ∧
        ∀ᶠ a in atField ν p μ, MagneticGap ν p (s a) (t a) (u a) C ε a W) :
    Observes ν p μ s t u R := by
  intro ε he
  let δ := ε / (7 * C)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨I, hI, W, hW, hreg, hm⟩ := h δ hd
  obtain ⟨q, hq⟩ := Quadrature.exists_grid hW ν p μ hd
  let F := Quadrature.sensor q hW
  refine ⟨_, _, F, regular_quadrature hreg q F (fun _ => rfl), ?_⟩
  filter_upwards [hm, hq] with a ha hcost
  obtain ⟨hs, hT, H, S, hS, hgap, happrox, hcut, ho⟩ := ha
  have hf : F.Supported ν p a (u a) := Quadrature.sensor_supported q hW ν p hT
  refine ⟨hf, ?_⟩
  have hb := Quadrature.marginal_of_gap (P := F.realize ν p a (u a))
    hs (Finset.Subset.refl _) Finset.subset_union_left Finset.subset_union_right
    (hS.mono Finset.subset_union_left) (hT.mono Finset.subset_union_left)
    (F.rule_eq ν p hf) hgap happrox hcost hcut hc ho
  have heq : δ * (7 * C) = ε := div_mul_cancel₀ _ (by positivity)
  exact hb.trans_eq (by linarith only [heq])

end UniqueCFT.Report
end
