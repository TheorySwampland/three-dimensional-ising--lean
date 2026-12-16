module

public import UniqueCFT.Entropy.Kosaki.Quadratic
public import UniqueCFT.Entropy.Kosaki.MatrixLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Weak convergence of the linear pairing and the two quadratic lower
bounds imply the outer test comparison. The quadratic bounds only use
mixed pairings against strong comparison tests, which may be chosen in
a slightly larger region. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Filter Matrix Mutual
open scoped Topology Matrix.Norms.L2Operator

section

variable {E : ℕ → Type*} {u : ∀ n, E n → ℝ} {q : ∀ n, E n → E n → ℝ}
    {d : ℝ}

/-- Strong comparison tests recover the limiting quadratic form from
below. The two real matrices are the parts of a complex test. -/
def SquareComparison (u : ∀ n, E n → ℝ) (q : ∀ n, E n → E n → ℝ) (d : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ Y Z : ∀ n, E n, ∃ a b : ℝ,
    Tendsto (fun n => u n (Y n)) atTop (𝓝 a) ∧
    Tendsto (fun n => q n (Y n) (Z n)) atTop (𝓝 b) ∧ d - η ≤ 2 * a - b

/-- A one-sided approximation by quadratic minorants. The comparison
vectors may live in a larger representation than the original matrices. -/
def SquareLower (D : ℕ → ℝ) (d : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ u q : ℕ → ℝ, ∃ a b : ℝ,
    Tendsto u atTop (𝓝 a) ∧ Tendsto q atTop (𝓝 b) ∧ d - η ≤ 2 * a - b ∧
      ∀ n, 2 * u n - q n ≤ D n

theorem SquareComparison.lower (h : SquareComparison u q d)
    {D : ℕ → ℝ} (hminor : ∀ n Y Z, 2 * u n Y - q n Y Z ≤ D n) :
    SquareLower D d := by
  intro η hη
  obtain ⟨Y, Z, a, b, hu, hq, he⟩ := h η hη
  exact ⟨_, _, a, b, hu, hq, he, fun n => hminor n (Y n) (Z n)⟩

/-- Lower semicontinuity follows by passing a single quadratic minorant
to the limit at each accuracy. -/
theorem SquareLower.eventually_ge {D : ℕ → ℝ} (h : SquareLower D d)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ n in atTop, d - η ≤ D n := by
  obtain ⟨u, q, a, b, hu, hq, he, hminor⟩ := h (η / 2) (half_pos hη)
  have hl := (hu.const_mul 2).sub hq
  filter_upwards [hl.eventually_const_lt (by linarith : d - η < 2 * a - b)] with n hn
  exact hn.le.trans (hminor n)

end

variable {I J : ℕ → Type*}
  [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
  {ρ X : ∀ n, Matrix (I n × J n) (I n × J n) ℝ}
  {k : ℕ → ℕ} {r d s : ℝ} {G : ℝ → ℝ}

/-- Scalar data extracted from a weak limit of tests. Matrix dimensions
may change along the extraction k. -/
structure WeakTestLimit (ρ X : ∀ n, Matrix (I n × J n) (I n × J n) ℝ)
    (k : ℕ → ℕ) (r d s : ℝ) : Prop where
  linear : Tendsto (fun n => (ρ (k n) * X (k n)).trace) atTop (𝓝 r)
  domain : SquareLower (fun n => domainPair (ρ (k n)) (X (k n)) (X (k n))) d
  range : SquareLower (fun n => rangePair (product (ρ (k n))) (X (k n)) (X (k n))) s

/-- The original matrices themselves can serve as the comparison space
when the approximating tests need no enlargement of the region. -/
theorem WeakTestLimit.of_matrix (hρ : ∀ n, (ρ n).PosSemidef)
    (hr : Tendsto (fun n => (ρ (k n) * X (k n)).trace) atTop (𝓝 r))
    (hd : SquareComparison (fun n => domainPair (ρ (k n)) (X (k n)))
    (fun n => domainSquare (ρ (k n))) d)
    (hs : SquareComparison (fun n => rangePair (product (ρ (k n))) (X (k n)))
    (fun n => rangeSquare (product (ρ (k n)))) s) : WeakTestLimit ρ X k r d s :=
  ⟨hr, hd.lower (fun n => domain_minorant (hρ (k n)) (X (k n))),
    hs.lower (fun n => range_minorant (product_posSemidef (hρ (k n))) (X (k n)))⟩

theorem WeakTestLimit.objective_upper (h : WeakTestLimit ρ X k r d s)
    {t η : ℝ} (ht : 0 < t) (hη : 0 < η) :
    ∀ᶠ n in atTop, objective (ρ (k n)) (product (ρ (k n))) t (X (k n)) ≤
      2 * r - (t * d + s) + η := by
  let δ := η / (3 + t)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : (3 + t) * δ = η := mul_div_cancel₀ _ (by positivity)
  have hd := h.domain.eventually_ge hδ
  have hs := h.range.eventually_ge hδ
  filter_upwards [h.linear.eventually_le_const (lt_add_of_pos_right r hδ), hd, hs]
    with n hn hdn hsn
  unfold domainPair at hdn
  unfold rangePair at hsn
  unfold objective
  linarith only [hn, mul_le_mul_of_nonneg_left hdn ht.le, hsn, he]

variable [∀ n, DecidableEq (I n)] [∀ n, DecidableEq (J n)]

/-- A further weak extraction from every subsequence suffices. The
limiting linear and quadratic values must be admissible for the outer
test supremum. This admissibility is a separate localization condition. -/
theorem outerComparison_of_extraction
    (he : ∀ X : ∀ n, Matrix (I n × J n) (I n × J n) ℝ,
      (∃ M : ℝ, ∀ n, ‖X n‖ ≤ M) → ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ r d s : ℝ, WeakTestLimit ρ X (φ ∘ ψ) r d s ∧
        ∀ t : ℝ, 0 < t → 2 * r - (t * d + s) ≤ G t) :
    OuterComparison ρ G := by
  intro t ht X hX η hη
  by_contra hn
  obtain ⟨φ, hφ, hb⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  obtain ⟨ψ, _, r, d, s, h, hu⟩ := he X hX φ hφ
  obtain ⟨n, hn⟩ := (h.objective_upper ht hη).exists
  exact hb (ψ n) (hn.trans (add_le_add (hu t ht) le_rfl))

end UniqueCFT.Entropy.Kosaki
end
