module

public import UniqueCFT.Entropy.Kosaki.Pattern
import Mathlib.Tactic.Ring

/-! Canonical finite reference weights for the two-copy construction.
A and B are the two boundary records. The spectator on each copy is
the other local alphabet, the other boundary, and the auxiliary record. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Transfer Fiber

namespace PatternWeights

variable {I J A B R : Type*} [Fintype I] [Fintype J] [Fintype R]
    [Fintype A] [Fintype B]

/-- Partial table at a given left boundary. -/
def leftTable (π : (A × B) × R → I × J → ℝ) (a : A)
    (c : J × B × R) (i : I) := π ((a, c.2.1), c.2.2) (i, c.1)

/-- Partial table at a given right boundary. -/
def rightTable (π : (A × B) × R → I × J → ℝ) (b : B)
    (c : I × A × R) (j : J) := π ((c.2.1, b), c.2.2) (c.1, j)

/-- Probability mass of the exterior labels. -/
def exterior (π : (A × B) × R → I × J → ℝ) (w : (A × B) × R) := ∑ x, π w x

/-- Conditional auxiliary law given the two boundary records. -/
def auxiliary (π : (A × B) × R → I × J → ℝ) (w : (A × B) × R) :=
  exterior π w / ∑ r, exterior π (w.1, r)

/-- Product of the two individual local and boundary marginal masses. -/
def marginal (π : (A × B) × R → I × J → ℝ) (b : A × B) (x : I × J) :=
  col (leftTable π b.1) x.1 * col (rightTable π b.2) x.2

/-- Conditional spectator mass at a fixed boundary. -/
def spectatorMass {C : Type*} [Fintype C] (T : C → I → ℝ) (c : C) :=
  row T c / ∑ j, row T j

variable [Nonempty I] [Nonempty J] [Nonempty R] [Nonempty A] [Nonempty B]
    {π : (A × B) × R → I × J → ℝ}

omit [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] in
theorem auxiliary_pos (hp : ∀ w x, 0 < π w x) (w : (A × B) × R) :
    0 < auxiliary π w := by
  have he (j : (A × B) × R) : 0 < exterior π j :=
    Finset.sum_pos (fun i _ => hp j i) Finset.univ_nonempty
  exact div_pos (he w) (Finset.sum_pos (fun i _ => he _) Finset.univ_nonempty)

theorem marginal_pos (hp : ∀ w x, 0 < π w x) (b : A × B) (x : I × J) :
    0 < marginal π b x :=
  mul_pos (Finset.sum_pos (fun _ _ => hp _ _) Finset.univ_nonempty)
    (Finset.sum_pos (fun _ _ => hp _ _) Finset.univ_nonempty)

private theorem spectator_unit {C : Type*} [Fintype C] [Nonempty C]
    {T : C → I → ℝ} (hp : ∀ c i, 0 < T c i) :
    ∑ c, Real.sqrt (spectatorMass T c) ^ 2 = 1 := by
  have hr (c : C) : 0 < row T c := Finset.sum_pos (fun _ _ => hp c _) Finset.univ_nonempty
  have hs : 0 < ∑ c, row T c := Finset.sum_pos (fun _ _ => hr _) Finset.univ_nonempty
  simp only [spectatorMass, Real.sq_sqrt (div_pos (hr _) hs).le, ← Finset.sum_div, div_self hs.ne']

/-- All weights are fixed by the full probability table. The two
conditional spectator laws are sampled independently. -/
def canonical (π : (A × B) × R → I × J → ℝ) (hp : ∀ w x, 0 < π w x) :
    PatternWeights (A × B) (Spectator I J A B R) R (I × J) where
  p := auxiliary π
  hp := auxiliary_pos hp
  g b x := Real.sqrt (marginal π b x)
  hg b x := Real.sqrt_pos.mpr (marginal_pos hp b x)
  c b w := Real.sqrt (spectatorMass (leftTable π b.1) w.1) *
    Real.sqrt (spectatorMass (rightTable π b.2) w.2)
  unit b := by
    have hl := spectator_unit (T := leftTable π b.1) (fun _ _ => hp _ _)
    have hr := spectator_unit (T := rightTable π b.2) (fun _ _ => hp _ _)
    rw [Fintype.sum_prod_type]
    simp only [mul_pow, ← Finset.mul_sum, hr, mul_one, hl]

theorem canonical_g_sq (hp : ∀ w x, 0 < π w x) (b : A × B) (x : I × J) :
    (canonical π hp).g b x ^ 2 = marginal π b x :=
  Real.sq_sqrt (marginal_pos hp b x).le

/-- The local change of measure on one copy. -/
def correctionRatio {C : Type*} [Fintype C] (T : C → I → ℝ) (c : C) (i : I) :=
  spectatorMass T c * col T i / T c i

private theorem spectator_pos {C : Type*} [Fintype C] [Nonempty C]
    {T : C → I → ℝ} (hp : ∀ c i, 0 < T c i) (c : C) :
    0 < spectatorMass T c := by
  have hr (k : C) : 0 < row T k := Finset.sum_pos (fun _ _ => hp k _) Finset.univ_nonempty
  exact div_pos (hr c) (Finset.sum_pos (fun _ _ => hr _) Finset.univ_nonempty)

theorem canonical_c_sq (hp : ∀ w x, 0 < π w x) (b : A × B) (w : Spectator I J A B R) :
    (canonical π hp).c b w ^ 2 = spectatorMass (leftTable π b.1) w.1 *
      spectatorMass (rightTable π b.2) w.2 := by
  have hl := spectator_pos (T := leftTable π b.1) (fun _ _ => hp _ _) w.1
  have hr := spectator_pos (T := rightTable π b.2) (fun _ _ => hp _ _) w.2
  simp only [canonical, mul_pow, Real.sq_sqrt hl.le, Real.sq_sqrt hr.le]

end PatternWeights

open MeasureTheory PatternWeights

variable {ι : Type*} [DecidableEq ι] {s t U : Finset ι}
    {A B R : Type*} [Fintype A] [Fintype B] [Fintype R]
    [Nonempty A] [Nonempty B] [Nonempty R]

/-- The full joint distribution in local and exterior coordinates. -/
def spinTable (ν : ProbabilityMeasure (ι → Bool)) (hd : Disjoint s t) (hu : s ∪ t ⊆ U)
    (e : Pattern (U \ (s ∪ t)) ≃ (A × B) × R) (w : (A × B) × R) (x : Pattern s × Pattern t) :=
  ν.toMeasure.real (cylinder ((recordPattern hd hu e).symm (w, x)))

/-- The reference weights of a strictly positive finite spin law. -/
def spinWeights (ν : ProbabilityMeasure (ι → Bool)) (hd : Disjoint s t) (hu : s ∪ t ⊆ U)
    (e : Pattern (U \ (s ∪ t)) ≃ (A × B) × R)
    (hp : ∀ x : Pattern U, 0 < ν.toMeasure.real (cylinder x)) :
    PatternWeights (A × B) (Spectator (Pattern s) (Pattern t) A B R) R (Pattern s × Pattern t) :=
  PatternWeights.canonical (spinTable ν hd hu e) (fun _ _ => hp _)

variable (ν : ProbabilityMeasure (ι → Bool)) (hd : Disjoint s t) (hu : s ∪ t ⊆ U)
    (e : Pattern (U \ (s ∪ t)) ≃ (A × B) × R)
    (hp : ∀ x : Pattern U, 0 < ν.toMeasure.real (cylinder x))

theorem spinWeights_ratio_sq (w : (A × B) × R) (x : Pattern s × Pattern t) :
    ((spinWeights ν hd hu e hp).ratio ν hd hu e w x) ^ 2 =
      let π := spinTable ν hd hu e
      π w x / (auxiliary π w * marginal π w.1 x) := by
  rw [ratio, div_pow, mul_pow, Real.sq_sqrt ((spinWeights ν hd hu e hp).hp w).le]
  have hg : (spinWeights ν hd hu e hp).g w.1 x ^ 2 = marginal (spinTable ν hd hu e) w.1 x :=
    canonical_g_sq (π := spinTable ν hd hu e) (fun _ _ => hp _) w.1 x
  rw [hg, patternAmplitude, Real.sq_sqrt measureReal_nonneg]
  rfl

/-- The square of the two-copy vacuum correction factors into the
ratios of the conditional local laws on the independent copies. -/
theorem spinWeights_correction_sq (b : A × B)
    (w : Spectator (Pattern s) (Pattern t) A B R) (x : Pattern s × Pattern t) :
    let π := spinTable ν hd hu e
    let W := spinWeights ν hd hu e hp
    (W.model ν hd hu e doubleEquiv).correction (b, w) x ^ 2 =
      correctionRatio (leftTable π b.1) w.1 x.1 *
        correctionRatio (rightTable π b.2) w.2 x.2 := by
  let π := spinTable ν hd hu e
  let W := spinWeights ν hd hu e hp
  let M := W.model ν hd hu e doubleEquiv
  have hv : M.vacuum (b, w) x = Real.sqrt (leftTable π b.1 w.1 x.1) *
      Real.sqrt (rightTable π b.2 w.2 x.2) := by
    simp only [M, TwoCopy.vacuum, vector, PiLp.toLp_apply, productAmplitude, model,
      W.amplitude_eq]
    rfl
  have hπ : ∀ w x, 0 < π w x := fun _ _ => hp _
  have hl : 0 < leftTable π b.1 w.1 x.1 := hπ _ _
  have hr : 0 < rightTable π b.2 w.2 x.2 := hπ _ _
  change (W.c b w * W.g b x / M.vacuum (b, w) x) ^ 2 = _
  rw [hv, div_pow, mul_pow, mul_pow, Real.sq_sqrt hl.le, Real.sq_sqrt hr.le]
  have hc : W.c b w ^ 2 = _ := canonical_c_sq hπ b w
  have hg : W.g b x ^ 2 = _ := canonical_g_sq hπ b x
  rw [hc, hg]
  simp only [correctionRatio, marginal, π, div_eq_mul_inv, mul_inv_rev]
  ring

end UniqueCFT.Entropy.Kosaki
end
