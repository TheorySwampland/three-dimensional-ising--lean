module

public import UniqueCFT.Entropy.Kosaki.Identification
public import UniqueCFT.Entropy.Kosaki.Commutation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A physical expectation determined by common finite Gram sums.
These bounds identify the same scalar on different approximating
families without extending the physical state to the ambient algebra. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Filter Fiber
open scoped Topology RealInnerProductSpace

variable {U V B C R : ℕ → Type*}
    [∀ n, Fintype (U n)] [∀ n, Fintype (V n)]
    [∀ n, Fintype (B n)] [∀ n, Fintype (C n)] [∀ n, Fintype (R n)]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : ∀ n, Matrix (U n × V n) (U n × V n) ℝ}
    {M : ∀ n, TwoCopy (ρ n) (B n) (C n) (R n)}
    {S : (∀ n, DoubleSpace (U n) (V n) (B n) (C n)) → E → Prop}
    {J : ∀ n, E →L[ℝ] DoubleSpace (U n) (V n) (B n) (C n)}
    {x : E →L[ℝ] E} {q r K L δ : ℝ}

/-- A fixed scalar is approximated by every accurate conditional Gram sum. -/
def GramBound (M : ∀ n, TwoCopy (ρ n) (B n) (C n) (R n))
    (S : (∀ n, DoubleSpace (U n) (V n) (B n) (C n)) → E → Prop)
    (K : ℝ) (x : E →L[ℝ] E) (q : ℝ) : Prop :=
  0 ≤ K ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ A : DensityApproximation M S δ,
    dist (A.evaluate x) q ≤ (3 * K + 1) * δ

def DensityApproximation.subsequence (A : DensityApproximation M (StrongApproximation J) δ)
    {k : ℕ → ℕ} (hk : StrictMono k) :
    DensityApproximation (fun n => M (k n)) (StrongApproximation (fun n => J (k n))) δ where
  m := A.m
  h n := A.h (k n)
  f n := A.f (k n)
  a := A.a
  b := A.b
  left i := (A.left i).subsequence hk
  right i j := (A.right i j).subsequence hk
  error := hk.tendsto_atTop.eventually A.error

namespace GramBound

theorem unique (hq : GramBound M S K x q) (hr : GramBound M S L x r)
    (ha : ∀ δ : ℝ, 0 < δ → Nonempty (DensityApproximation M S δ)) : q = r := by
  have hK := hq.1
  have hL := hr.1
  by_contra hn
  have hd := dist_pos.mpr hn
  let δ := min 1 (dist q r / (3 * (K + L) + 3))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 := min_le_left _ _
  have he : (3 * (K + L) + 3) * δ ≤ dist q r :=
    (le_div_iff₀' (by positivity : 0 < 3 * (K + L) + 3)).mp (min_le_right _ _)
  obtain ⟨A⟩ := ha δ hδ
  have hh := dist_triangle q (A.evaluate x) r
  rw [dist_comm q (A.evaluate x)] at hh
  linarith only [hh, he, hδ, hq.2 δ hδ hδ' A, hr.2 δ hδ hδ' A]

/-- Weak convergence on the limiting Hilbert space preserves expectation
values when the finite approximants have a common operator bound. -/
theorem closed_under_limits {y : ℕ → E →L[ℝ] E} {l : ℕ → ℝ}
    (h : ∀ j, GramBound M S K (y j) (l j))
    (ha : ∀ δ : ℝ, 0 < δ → Nonempty (DensityApproximation M S δ))
    (hy : ∀ u v, Tendsto (fun j => ⟪u, y j v⟫) atTop (𝓝 ⟪u, x v⟫)) :
    ∃ q, Tendsto l atTop (𝓝 q) ∧ GramBound M S K x q := by
  have hK := (h 0).1
  have heval {δ : ℝ} (A : DensityApproximation M S δ) :
      Tendsto (fun j => A.evaluate (y j)) atTop (𝓝 (A.evaluate x)) :=
    tendsto_finsetSum _ fun _ _ => tendsto_finsetSum _ fun _ _ => hy _ _
  have hc : CauchySeq l := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    let δ := min 1 (ε / (4 * (3 * K + 1)))
    have hδ : 0 < δ := by unfold δ; positivity
    have hδ' : δ ≤ 1 := min_le_left _ _
    have he : 4 * (3 * K + 1) * δ ≤ ε :=
      (le_div_iff₀' (by positivity : 0 < 4 * (3 * K + 1))).mp (min_le_right _ _)
    obtain ⟨A⟩ := ha δ hδ
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (heval A).cauchySeq (ε / 2) (half_pos hε)
    refine ⟨N, fun i hi j hj => ?_⟩
    have hh := dist_triangle4 (l i) (A.evaluate (y i)) (A.evaluate (y j)) (l j)
    rw [dist_comm (l i) (A.evaluate (y i))] at hh
    linarith only [hh, he, hN i hi j hj, (h i).2 δ hδ hδ' A, (h j).2 δ hδ hδ' A]
  obtain ⟨a, ht⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨a, ht, hK, fun δ hδ hu A =>
    le_of_tendsto' ((heval A).dist ht) fun j => (h j).2 δ hδ hu A⟩

variable [∀ n, DecidableEq (B n)]
    {Y : ∀ n, DoubleSpace (U n) (V n) (B n) (C n) →L[ℝ]
      DoubleSpace (U n) (V n) (B n) (C n)}

theorem of_tendsto (hρ : ∀ n, (ρ n).trace = 1) (hK : ∀ n, ‖Y n‖ ≤ K)
    (hb : PreservesBoundary Y) (hx : WeakPairing S Y x)
    (ht : Tendsto (fun n => weightedPair (M n).p (Y n) (M n).joint (M n).joint)
      atTop (𝓝 q)) : GramBound M S K x q :=
  ⟨(norm_nonneg _).trans (hK 0), fun _ hδ hu A => A.evaluate_close hρ hδ hu hK hb hx ht⟩

/-- Both existence and identification use only common density data. -/
theorem exists_of_weak (hρ : ∀ n, (ρ n).trace = 1) (hK : ∀ n, ‖Y n‖ ≤ K)
    (hb : PreservesBoundary Y) (hx : WeakPairing S Y x)
    (ha : ∀ δ : ℝ, 0 < δ → Nonempty (DensityApproximation M S δ)) :
    ∃ q, Tendsto (fun n => weightedPair (M n).p (Y n) (M n).joint (M n).joint)
      atTop (𝓝 q) ∧ GramBound M S K x q := by
  have hl := exists_limit_of_gram (p := fun n => (M n).p) (z := fun n => (M n).joint)
    (fun n => (M n).nonneg) hK (fun n => ((M n).energy_joint.trans (hρ n)).le)
  obtain ⟨q, hq⟩ := hl (fun δ hδ => by
    obtain ⟨A⟩ := ha δ hδ
    refine ⟨_, A.gram hb hx, ?_⟩
    filter_upwards [A.error] with n hn
    change energy (M n).p (recordVector (M n).g (M n).c (M n).D -
      gramVector (project _ Prod.fst) (A.h n) (fun i => embed (M n).g (M n).c (A.f n i))) ≤ _
    rw [energy_error (M n).g (M n).unit]
    exact hn)
  exact ⟨q, hq, of_tendsto hρ hK hb hx hq⟩

end GramBound
end UniqueCFT.Entropy.Kosaki
end
