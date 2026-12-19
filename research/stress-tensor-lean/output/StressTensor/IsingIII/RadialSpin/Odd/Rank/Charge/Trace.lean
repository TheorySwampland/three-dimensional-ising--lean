module

public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Charge.Detection
public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Trace.Main

/-! Contract the rotation charge with one further tensor slot.
The resulting states read the trace of the linear flux because all
traces among its current indices vanish. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd.Rank

open UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {n : ℕ} {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) {B : Index (n+3) → Space μ}

def contract (B : Index (n+3) → Space μ) (v : Index (n+1)) : Space μ :=
  ∑ a : Fin 3, B (Fin.cons a (Fin.cons (v 0) (Fin.cons a (Fin.tail v))))

theorem contract_records {L : Ambient μ → Index (n+3) → ℝ}
    (hr : ∀ v, Records (B v) (fun G => skew (L G) v))
    (hl : ∀ G, lowerSymmetric (L G)) (ht : ∀ G, lowerTracefree (L G)) (v : Index (n+1)) :
    Records (contract B v) (fun G => traceHead (L G) v) := by
  intro G hG
  have he := traceHead_skew (hl G) (ht G) (v 0) (Fin.tail v)
  rw [Fin.cons_self_tail] at he
  dsimp only
  rw [contract, Submodule.coe_sum, sum_inner, he]
  exact Finset.sum_congr rfl fun _ _ => hr _ G hG

theorem contract_mode (hm : ∀ v, Mode hs d (B v)) (v : Index (n+1)) :
    Mode hs d (contract B v) := by
  intro t ht
  rw [contract, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => hm _ t ht

theorem contract_even (he : ∀ v, UniqueCFT.Radial.Even hμ (B v)) (v : Index (n+1)) :
    UniqueCFT.Radial.Even hμ (contract B v) := by
  rw [UniqueCFT.Radial.Even, contract, map_sum]
  exact Finset.sum_congr rfl fun _ _ => he _

theorem contract_odd (ho : ∀ v, spin hμ (B v) = -B v) (v : Index (n+1)) :
    spin hμ (contract B v) = -contract B v := by
  rw [contract, map_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => ho _

end StressTensor.IsingIII.RadialSpin.Odd.Rank
end
