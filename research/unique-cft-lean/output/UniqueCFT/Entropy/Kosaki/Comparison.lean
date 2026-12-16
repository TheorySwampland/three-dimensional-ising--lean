module

public import UniqueCFT.Entropy.Kosaki.GramBound
public import UniqueCFT.Entropy.Kosaki.TrialLimit
import Mathlib.Tactic.Ring

/-! Comparison of a weak limit with strongly approximating outer words.
No functional on the ambient algebra is assumed. The joint-state limit
and its quadratic lower bound are obtained from the same finite Gram
approximations, evaluated on the words and their mixed products. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Filter ContinuousLinearMap Fiber PulseWord.Algebra
open scoped Topology RealInnerProductSpace

variable {U V B C R : ℕ → Type*}
    [∀ n, Fintype (U n)] [∀ n, Fintype (V n)]
    [∀ n, Fintype (B n)] [∀ n, Fintype (C n)] [∀ n, Fintype (R n)]
    [∀ n, DecidableEq (B n)]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ρ : ∀ n, Matrix (U n × V n) (U n × V n) ℝ}
    {M : ∀ n, TwoCopy (ρ n) (B n) (C n) (R n)}
    {S : (∀ n, DoubleSpace (U n) (V n) (B n) (C n)) → E → Prop}
    {J : ∀ n, E →L[ℝ] DoubleSpace (U n) (V n) (B n) (C n)}
    {X : ∀ n, DoubleSpace (U n) (V n) (B n) (C n) →L[ℝ]
      DoubleSpace (U n) (V n) (B n) (C n)}
    {x : E →L[ℝ] E} {v : E} {Ω : H} {P Q : VonNeumannAlgebra H}

/-- A family of comparison words indexed by j. Only these strong words
are required to have known physical evaluations, for each fixed j.
The test X extracted from the original sequence does not appear here. -/
structure ComparisonWords (M : ∀ n, TwoCopy (ρ n) (B n) (C n) (R n))
    (S : (∀ n, DoubleSpace (U n) (V n) (B n) (C n)) → E → Prop)
    (x : E →L[ℝ] E) (v : E) (Ω : H) (P Q : VonNeumannAlgebra H) where
  trial : ℕ → Trial P Q
  y : ℕ → E →L[ℝ] E
  Y : ℕ → ∀ n, DoubleSpace (U n) (V n) (B n) (C n) →L[ℝ]
    DoubleSpace (U n) (V n) (B n) (C n)
  K : ℝ
  bounded : ∀ j n, ‖Y j n‖ ≤ K
  boundary : ∀ j, PreservesBoundary (Y j)
  strong : ∀ j, StrongAction S (Y j) (y j)
  approximate : ∀ a, Tendsto (fun j => y j a) atTop (𝓝 (x a))
  linear : ∀ j, Tendsto (fun n => weightedPair (M n).p (Y j n) (M n).joint (M n).joint)
    atTop (𝓝 (inner ℂ Ω ((trial j).joint Ω)).re)
  square : ∀ j, Tendsto (fun n => weightedPair (M n).p
    ((adjoint (Y j n)).comp (Y j n)) (M n).joint (M n).joint)
    atTop (𝓝 (‖(trial j).joint Ω‖ ^ 2))
  reference : Tendsto (fun j => ‖(trial j).reference Ω‖ ^ 2) atTop (𝓝 (‖adjoint x v‖ ^ 2))

namespace ComparisonWords

def subsequence (W : ComparisonWords M (StrongApproximation J) x v Ω P Q)
    {k : ℕ → ℕ} (hk : StrictMono k) :
    ComparisonWords (fun n => M (k n)) (StrongApproximation (fun n => J (k n))) x v Ω P Q where
  trial := W.trial
  y := W.y
  Y j n := W.Y j (k n)
  K := W.K
  bounded j n := W.bounded j (k n)
  boundary j n := W.boundary j (k n)
  strong j := (W.strong j).subsequence hk
  approximate := W.approximate
  linear j := (W.linear j).comp hk.tendsto_atTop
  square j := (W.square j).comp hk.tendsto_atTop
  reference := W.reference

variable (W : ComparisonWords M S x v Ω P Q)
    (hρ : ∀ n, (ρ n).trace = 1)
    (ha : ∀ δ : ℝ, 0 < δ → Nonempty (DensityApproximation M S δ))
    (hs : ∀ u w b c, S u b → S w c → Tendsto (fun n => ⟪u n, w n⟫) atTop (𝓝 ⟪b, c⟫))
    (hb : PreservesBoundary X) (hx : WeakPairing S X x)

include hρ ha hs hb hx

/-- The weak pairing limit agrees with the limit of the linear terms
of the approximating trials. -/
theorem linear_limit :
    ∃ r, Tendsto (fun n => weightedPair (M n).p (X n) (M n).joint (M n).joint)
      atTop (𝓝 r) ∧ Tendsto (fun j => (inner ℂ Ω ((W.trial j).joint Ω)).re) atTop (𝓝 r) := by
  obtain ⟨K, hK⟩ := hx.bounded
  obtain ⟨r, hr, hgr⟩ := GramBound.exists_of_weak hρ hK hb hx ha
  have hg := fun j => GramBound.of_tendsto hρ (W.bounded j) (W.boundary j)
    ((W.strong j).weak hs) (W.linear j)
  obtain ⟨q, hq, hgq⟩ := GramBound.closed_under_limits hg ha (x := x)
    (fun u w => tendsto_const_nhds.inner (𝕜 := ℝ) (W.approximate w))
  exact ⟨r, hr, (hgr.unique hgq ha).symm ▸ hq⟩

/-- A common finite Gram approximation identifies the limits of the
mixed and pure quadratic terms. The weak square is bounded below by
their polarization. -/
theorem square_lower :
    ∃ d, SquareLower (fun n => weightedPair (M n).p
      ((adjoint (X n)).comp (X n)) (M n).joint (M n).joint) d ∧
      Tendsto (fun j => ‖(W.trial j).joint Ω‖ ^ 2) atTop (𝓝 d) := by
  obtain ⟨K, hK⟩ := hx.bounded
  have hB := (norm_nonneg _).trans (W.bounded 0 0)
  have hm (j n : ℕ) : ‖(adjoint (W.Y j n)).comp (X n)‖ ≤ W.K * K := by
    refine ((adjoint (W.Y j n)).opNorm_comp_le (X n)).trans ?_
    rw [adjoint.norm_map]
    exact mul_le_mul (W.bounded j n) (hK n) (norm_nonneg _) hB
  have hp (j n : ℕ) : ‖(adjoint (W.Y j n)).comp (W.Y j n)‖ ≤ W.K * W.K := by
    refine ((adjoint (W.Y j n)).opNorm_comp_le (W.Y j n)).trans ?_
    rw [adjoint.norm_map]
    exact mul_le_mul (W.bounded j n) (W.bounded j n) (norm_nonneg _) hB
  choose l hl hl' using fun j => GramBound.exists_of_weak hρ (hm j)
    ((W.boundary j).adjoint_left hb) (hx.adjoint_left (W.strong j)) ha
  have hg := fun j => GramBound.of_tendsto hρ (hp j)
    ((W.boundary j).adjoint_left (W.boundary j))
    (((W.strong j).weak hs).adjoint_left (W.strong j)) (W.square j)
  obtain ⟨d, hd, hgd⟩ := GramBound.closed_under_limits hg ha (x := (adjoint x).comp x)
    (fun u w => by
      simp only [ContinuousLinearMap.comp_apply, adjoint_inner_right]
      exact (W.approximate u).inner (𝕜 := ℝ) (W.approximate w))
  obtain ⟨c, hc, hgc⟩ := GramBound.closed_under_limits hl' ha (x := (adjoint x).comp x)
    (fun u w => by
      simp only [ContinuousLinearMap.comp_apply, adjoint_inner_right]
      exact (W.approximate u).inner (𝕜 := ℝ) tendsto_const_nhds)
  rw [hgc.unique hgd ha] at hc
  refine ⟨d, ?_, hd⟩
  intro η hη
  have he := (hc.const_mul 2).sub hd
  rw [show 2 * d - d = d by ring] at he
  obtain ⟨j, hj⟩ := (he.eventually_const_lt (sub_lt_self d hη)).exists
  exact ⟨_, _, _, _, hl j, W.square j, hj.le,
    fun n => weightedPair_minorant (M n).nonneg (M n).joint (X n) (W.Y j n)⟩

end ComparisonWords
end UniqueCFT.Entropy.Kosaki
end
