module

public import UniqueCFT.Lattice.Strip.Window.Keep.TrialPair
public import UniqueCFT.Entropy.Kosaki.Transfer
import UniqueCFT.Entropy.MatrixPinchTrial

/-! Restriction of outer test extraction to a smaller pair of finite
records. The subsequence and all three limiting scalars are retained. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Germ

open Entropy Kosaki QFTModel.Ising3D
open scoped Matrix.Norms.L2Operator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {A B : VonNeumannAlgebra H} {ν : CriticalState}
    {P Q : ℕ → Pair} {V : ℕ → Finset PlaneSite}

theorem outer_restrict (ha : ∀ n, (P n).first ⊆ (Q n).first)
    (hb : ∀ n, (P n).second ⊆ (Q n).second)
    (hV : ∀ n, (Q n).first ∪ (Q n).second ⊆ V n)
    (h : OuterTrialsOn (fun n => (Q n).restricted ν (V n)) Ω A B (Keep.tests ha hb)) :
    OuterTrials (fun n => (P n).restricted ν (V n)) Ω A B := by
  intro X hX φ hφ
  let Y := fun n => Keep.lift (ha n) (hb n) (X n)
  obtain ⟨M,hM⟩ := hX
  have hy : ∃ M : ℝ, ∀ n, ‖Y n‖ ≤ M :=
    ⟨M,fun n => (Keep.trial_norm_le (ha n) (hb n) _).trans (hM n)⟩
  obtain ⟨ψ,hψ,r,d,s,hw,hc⟩ := h Y (fun n => ⟨X n,rfl⟩) hy φ hφ
  let k := φ ∘ ψ
  refine ⟨ψ,hψ,r,d,s,⟨?_,?_,?_⟩,hc⟩
  · exact hw.linear.congr fun n =>
      Keep.trial_linear (ha (k n)) (hb (k n)) ν (hV (k n)) (X (k n))
  · exact hw.domain.mono fun n =>
      (Keep.trial_domain (ha (k n)) (hb (k n)) ν (hV (k n)) (X (k n)) (X (k n))).le
  · exact hw.range.mono fun n =>
      (Keep.trial_range (ha (k n)) (hb (k n)) ν (hV (k n)) (X (k n)) (X (k n))).le

end UniqueCFT.StripWindow.Germ
end
