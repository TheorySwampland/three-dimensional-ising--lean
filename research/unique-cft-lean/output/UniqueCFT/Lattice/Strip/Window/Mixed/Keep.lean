module

public import UniqueCFT.Lattice.Strip.Window.Keep.Trial
public import UniqueCFT.Entropy.Kosaki.KeepTransport
public import UniqueCFT.Entropy.MatrixPinchTrial

/-! A finite test on a mixed pair extends by identities to the containing
unmeasured windows. The two recorded alphabets are still preserved
after relabeling the two copies. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Filter ContinuousLinearMap _root_.UniqueCFT.Entropy.Kosaki.Fiber

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [CompleteSpace E]
    {U V B C U' V' B' C' : ℕ → Type*}
    [∀ n, Fintype (U n)] [∀ n, Fintype (V n)] [∀ n, Fintype (B n)] [∀ n, Fintype (C n)]
    [∀ n, Fintype (U' n)] [∀ n, Fintype (V' n)] [∀ n, Fintype (B' n)] [∀ n, Fintype (C' n)]
    [∀ n, DecidableEq (U n)] [∀ n, DecidableEq (V n)]
    [∀ n, DecidableEq (U' n)] [∀ n, DecidableEq (V' n)]
    {J : ∀ n, E →L[ℝ] DoubleSpace (U n) (V n) (B n) (C n)}
    {J' : ∀ n, E →L[ℝ] DoubleSpace (U' n) (V' n) (B' n) (C' n)}
    {W : Set (E →L[ℝ] E)}
    {Keep₀ : ∀ n, Matrix (U n × V n) (U n × V n) ℝ → Prop}
    {Keep : ∀ n, Matrix (U' n × V' n) (U' n × V' n) ℝ → Prop}

set_option synthInstance.maxHeartbeats 100000 in
theorem ExteriorWordsOn.transport (h : ExteriorWordsOn J W Keep₀)
    (e : ∀ n, DoubleSpace (U n) (V n) (B n) (C n) ≃ₗᵢ[ℝ]
      DoubleSpace (U' n) (V' n) (B' n) (C' n))
    (he : ∀ n x, e n (J n x) = J' n x)
    (ht : ∀ n T, Keep n T → ∃ X, Keep₀ n X ∧ ∀ v,
      e n (act (B n × C n) X v) = act (B' n × C' n) T (e n v)) :
    ExteriorWordsOn J' W Keep := by
  intro y hy
  obtain ⟨Y,ha,hb,hc⟩ := h y hy
  refine ⟨_,ha.transport e he,?_,?_⟩
  · have he' : (fun n => adjoint ((e n).conjStarAlgEquiv (Y n))) =
        fun n => (e n).conjStarAlgEquiv (adjoint (Y n)) := by
      funext n
      rw [← star_eq_adjoint, ← star_eq_adjoint, map_star]
    rw [he']
    exact hb.transport e he
  filter_upwards [hc] with n hn
  intro T hT
  obtain ⟨X,hk,hX⟩ := ht n T hT
  have he' : (e n).conjStarAlgEquiv (act (B n × C n) X) = act (B' n × C' n) T := by
    apply ContinuousLinearMap.ext
    intro v
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, hX,
      LinearIsometryEquiv.apply_symm_apply]
  rw [← he']
  exact (hn X hk).map (e n).conjStarAlgEquiv

end UniqueCFT.Entropy.Kosaki

namespace UniqueCFT.StripWindow.Mixed

open Entropy Kosaki Mutual QFTModel.Ising3D
open scoped Matrix.Norms.L2Operator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {A B : VonNeumannAlgebra H} {ν : CriticalState}
    {P Q : ℕ → Pair} {V : ℕ → Finset PlaneSite}

variable {S T L R : ℕ → Type*} [∀ n, DecidableEq (L n)] [∀ n, DecidableEq (R n)]
    (e : ∀ n, Pattern (P n).first ≃ S n × L n) (f : ∀ n, Pattern (P n).second ≃ T n × R n)

def tests (ha : ∀ n, (P n).first ⊆ (Q n).first) (hb : ∀ n, (P n).second ⊆ (Q n).second)
    (n : ℕ) (Y : Keep.Table (Q n)) : Prop :=
  ∃ X : Keep.Table (P n), readPair (e n) (f n) X = X ∧ Y = Keep.lift (ha n) (hb n) X

theorem outer_restrict (ha : ∀ n, (P n).first ⊆ (Q n).first)
    (hb : ∀ n, (P n).second ⊆ (Q n).second)
    (hV : ∀ n, (Q n).first ∪ (Q n).second ⊆ V n)
    (h : OuterTrialsOn (fun n => (Q n).restricted ν (V n)) Ω A B (tests e f ha hb)) :
    RecordOuterTrials e f (fun n => (P n).restricted ν (V n)) Ω A B := by
  intro X hk hX φ hφ
  let Y := fun n => Keep.lift (ha n) (hb n) (X n)
  obtain ⟨M,hM⟩ := hX
  have hy : ∃ M : ℝ, ∀ n, ‖Y n‖ ≤ M :=
    ⟨M,fun n => (Keep.trial_norm_le (ha n) (hb n) _).trans (hM n)⟩
  obtain ⟨ψ,hψ,r,d,s,hw,hc⟩ := h Y (fun n => ⟨X n,hk n,rfl⟩) hy φ hφ
  let k := φ ∘ ψ
  refine ⟨ψ,hψ,r,d,s,⟨?_,?_,?_⟩,hc⟩
  · exact hw.linear.congr fun n =>
      Keep.trial_linear (ha (k n)) (hb (k n)) ν (hV (k n)) (X (k n))
  · exact hw.domain.mono fun n =>
      (Keep.trial_domain (ha (k n)) (hb (k n)) ν (hV (k n)) (X (k n)) (X (k n))).le
  · exact hw.range.mono fun n =>
      (Keep.trial_range (ha (k n)) (hb (k n)) ν (hV (k n)) (X (k n)) (X (k n))).le

end UniqueCFT.StripWindow.Mixed
end

