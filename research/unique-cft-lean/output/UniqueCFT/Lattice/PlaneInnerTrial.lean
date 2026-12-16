module

public import UniqueCFT.Lattice.PlaneInnerMultiply
public import UniqueCFT.Lattice.PlaneInnerWord
public import UniqueCFT.Lattice.PlaneRecordObserve

/-!
# Interior trials in the algebra of approximated real words

The moving-alphabet construction uses ordinary local multipliers and
the reference-ring update, including the case of a shared classical
register. The remaining hypotheses concern the physical evaluations of
the limiting words.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Realization

open Entropy Filter MeasureTheory
open scoped Topology RealInnerProductSpace
open Kosaki Kosaki.Fiber Mutual QFTModel.Ising3D ContinuousLinearMap PulseWord.Algebra

set_option synthInstance.maxSize 1024

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {ν : CriticalState} {P : ℕ → Pair}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (M : Realization P ν μ E)

theorem innerWord_multiply {U V : ℕ → Type*} [∀ n, DecidableEq (V n)]
    (k : ∀ n, Windows P n ≃ U n × V n)
    {y : E →L[ℝ] E} (m : ∀ n, Windows P n → ℝ)
    (hb : ∀ n w, |m n w| ≤ 1) {g : α → ℝ}
    (ht : TendstoInMeasure μ (fun n ω => m n (M.insideSample n ω)) atTop g)
    (hy : ∀ a, M.embed (y a) =ᵐ[μ] fun ω => g ω * M.embed a ω) :
    M.InnerWord k y :=
  ⟨_, fun n => readOn_diagonal (k n) (m n), M.innerAction_multiply m hb ht hy⟩

theorem innerWord_resample {S T L R : ℕ → Finset PlaneSite}
    (hl : ∀ n, Disjoint (S n) (L n)) (hu : ∀ n, S n ∪ L n = (P n).first)
    (hr : ∀ n, Disjoint (T n) (R n)) (hv : ∀ n, T n ∪ R n = (P n).second)
    (s : ∀ n, Patch (P n).first) (t : ∀ n, Patch (P n).second)
    (hs : ∀ n, Disjoint (L n) (s n).sites) (ht : ∀ n, Disjoint (R n) (t n).sites)
    {K : ℝ} {g : α → ℝ} {Q : Submodule ℝ E} [Q.HasOrthogonalProjection]
    {m : E →L[ℝ] E}
    (hK : 0 ≤ K) (hb : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ,
      |M.flip.patchFactor (M.flipLeft s) (M.flipRight t) n ω| ≤ K)
    (hlim : TendstoInMeasure μ (M.flip.patchFactor (M.flipLeft s) (M.flipRight t)) atTop g)
    (hg : GermLimit M.embed Q (M.flip.patchSpace (M.flipLeft s) (M.flipRight t)))
    (hm : ∀ a, M.embed (m a) =ᵐ[μ] fun ω => g ω * M.embed a ω) :
    M.InnerWord (recordSplit hl hu hr hv) (m.comp (Q.starProjection.comp m)) :=
  ⟨_,fun n => Pair.innerGenerator_preserves (s n) (t n) ν (hl n) (hu n)
      (hr n) (hv n) (hs n) (ht n), M.innerAction_resample s t hK hb hlim hg hm⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Ω : H} {A B : VonNeumannAlgebra H}
    {S T L R : ℕ → Type*} [∀ n, DecidableEq (L n)] [∀ n, DecidableEq (R n)]

theorem recordInterior_of_words (e : ∀ n, Pattern (P n).first ≃ S n × L n)
    (f : ∀ n, Pattern (P n).second ≃ T n × R n)
    (h : ∀ u : Trial A B, ∃ (y z : E →L[ℝ] E) (d c : ℝ),
      M.InnerWord (fun n => regroup (e n) (f n)) y ∧
      M.InnerWord (fun n => regroup (e n) (f n)) z ∧
      DensityRecovery M.model (StrongApproximation M.compare) ((adjoint y).comp y) d ∧
      DensityRecovery M.model (StrongApproximation M.compare) ((adjoint z).comp z) c ∧
      DensityRecovery M.model (StrongApproximation M.compare) y (inner ℂ Ω (u.joint Ω)).re ∧
      d + c = ‖u.joint Ω‖ ^ 2 ∧
      ‖adjoint y M.vacuum‖ ^ 2 + ‖adjoint z M.vacuum‖ ^ 2 = ‖u.reference Ω‖ ^ 2) :
    M.RecordInterior e f Ω A B := by
  intro u
  obtain ⟨y,z,d,c,⟨Y,hY,hy⟩,⟨Z,hZ,hz⟩,hd,hc,hl,hj,hp⟩ := h u
  exact ⟨Y,Z,y,z,d,c,hY,hZ,hy.square hd,hz.square hc,hl,hj,hp⟩

end UniqueCFT.StripWindow.Realization
end
