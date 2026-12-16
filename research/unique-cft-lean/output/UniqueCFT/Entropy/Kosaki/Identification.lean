module

public import UniqueCFT.Entropy.Kosaki.PhysicalLimit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Identification of the physical pairing on the outer algebra.
An observable-independent density approximation and convergence on a
bounded family of approximating words suffice. A weakly converging
sequence need not carry its own assumption of physical convergence. -/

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
    {x : E →L[ℝ] E} {q : ℝ}

/-- One finite approximation to the density, common to all test operators. -/
structure DensityApproximation (M : ∀ n, TwoCopy (ρ n) (B n) (C n) (R n))
    (S : (∀ n, DoubleSpace (U n) (V n) (B n) (C n)) → E → Prop) (δ : ℝ) where
  m : ℕ
  h : ∀ n, Fin m → R n → ℝ
  f : ∀ n, Fin m → B n → U n × V n → ℝ
  a : Fin m → E
  b : Fin m → Fin m → E
  left : ∀ i, S (fun n => embed (M n).g (M n).c (f n i)) (a i)
  right : ∀ i j, S (fun n => (M n).conditionalVector (h n) i j
    (embed (M n).g (M n).c (f n j))) (b i j)
  error : ∀ᶠ n in atTop, (∑ ω, (M n).p ω * ∑ u, (M n).g ω.1 u ^ 2 *
    ((M n).D ω u - separated (h n) (f n) ω u) ^ 2) ≤ δ ^ 2

variable [∀ n, DecidableEq (B n)]
    {Y : ∀ n, DoubleSpace (U n) (V n) (B n) (C n) →L[ℝ]
      DoubleSpace (U n) (V n) (B n) (C n)} {δ K : ℝ}

/-- Approximation by bounded words on which the physical expectation
is already known. The word index j is independent of lattice index n. -/
def WordPairing (M : ∀ n, TwoCopy (ρ n) (B n) (C n) (R n))
    (S : (∀ n, DoubleSpace (U n) (V n) (B n) (C n)) → E → Prop)
    (x : E →L[ℝ] E) (q : ℝ) : Prop :=
  ∃ (K : ℝ) (Y : ℕ → ∀ n, DoubleSpace (U n) (V n) (B n) (C n) →L[ℝ]
      DoubleSpace (U n) (V n) (B n) (C n)) (y : ℕ → E →L[ℝ] E) (l : ℕ → ℝ),
    (∀ j n, ‖Y j n‖ ≤ K) ∧ (∀ j, PreservesBoundary (Y j)) ∧
    (∀ j, WeakPairing S (Y j) (y j)) ∧
    (∀ j, Tendsto (fun n => weightedPair (M n).p (Y j n) (M n).joint (M n).joint)
      atTop (𝓝 (l j))) ∧
    (∀ u v, Tendsto (fun j => ⟪u, y j v⟫) atTop (𝓝 ⟪u, x v⟫)) ∧
    Tendsto l atTop (𝓝 q)

namespace DensityApproximation

variable (A : DensityApproximation M S δ)

def evaluate (x : E →L[ℝ] E) := ∑ i, ∑ j, ⟪A.a i, x (A.b i j)⟫

def gram (hY : PreservesBoundary Y) (hx : WeakPairing S Y x) :
    GramApproximation (fun n => (M n).p) Y A.m where
  P _ := project _ Prod.fst
  symmetric _ := project_symmetric _
  project _ := project_idem _
  commute := hY
  h := A.h
  ξ n i := embed (M n).g (M n).c (A.f n i)
  entry i j := ⟪A.a i, x (A.b i j)⟫
  pairing i j := by
    simp only [TwoCopy.gramAction_eq]
    exact hx.pair _ _ _ _ (A.left i) (A.right i j)

theorem evaluate_close (hρ : ∀ n, (ρ n).trace = 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hK : ∀ n, ‖Y n‖ ≤ K)
    (hY : PreservesBoundary Y) (hx : WeakPairing S Y x)
    (hq : Tendsto (fun n => weightedPair (M n).p (Y n) (M n).joint (M n).joint)
      atTop (𝓝 q)) : dist (A.evaluate x) q ≤ (3 * K + 1) * δ := by
  rw [dist_comm]
  apply le_of_tendsto (hq.dist (tendsto_const_nhds (x := A.evaluate x)))
  let G := A.gram hY hx
  have he : ∀ᶠ n in atTop, energy (M n).p ((M n).joint - G.vector n) ≤ δ ^ 2 := by
    filter_upwards [A.error] with n hn
    change energy (M n).p (recordVector (M n).g (M n).c (M n).D -
      gramVector (project _ Prod.fst) (A.h n) (fun i => embed (M n).g (M n).c (A.f n i))) ≤ _
    rw [energy_error (M n).g (M n).unit]
    exact hn
  exact (G.eventually_dist (fun n => (M n).nonneg) hK
    (fun n => ((M n).energy_joint.trans (hρ n)).le) hδ hδ' he).mono fun _ hn => hn.le

end DensityApproximation

/-- The same finite Gram approximation bounds the error first on
bounded words and then on their weak limits. -/
theorem WordPairing.recover (h : WordPairing M S x q)
    (hρ : ∀ n, (ρ n).trace = 1)
    (ha : ∀ δ : ℝ, 0 < δ → Nonempty (DensityApproximation M S δ)) :
    DensityRecovery M S x q := by
  obtain ⟨K, Z, y, l, hK, hb, hw, hq, hy, hl⟩ := h
  intro η hη
  have hk := (norm_nonneg _).trans (hK 0 0)
  let δ := min 1 (η / (3 * K + 1))
  have hδ : 0 < δ := by unfold δ; positivity
  have he : (3 * K + 1) * δ ≤ η :=
    (le_div_iff₀' (by positivity : 0 < 3 * K + 1)).mp (min_le_right _ _)
  have hle : δ ≤ η := by nlinarith only [he, mul_nonneg hk hδ.le]
  obtain ⟨A⟩ := ha δ hδ
  refine ⟨A.m, A.h, A.f, A.a, A.b, A.left, A.right,
    A.error.mono (fun _ hn => hn.trans (pow_le_pow_left₀ hδ.le hle _)), ?_⟩
  have ht : Tendsto (fun j => A.evaluate (y j)) atTop (𝓝 (A.evaluate x)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun k _ => hy _ _
  exact le_of_tendsto' (ht.dist hl) fun j =>
    (A.evaluate_close hρ hδ (min_le_left _ _) (hK j) (hb j) (hw j) (hq j)).trans he

end UniqueCFT.Entropy.Kosaki
end
