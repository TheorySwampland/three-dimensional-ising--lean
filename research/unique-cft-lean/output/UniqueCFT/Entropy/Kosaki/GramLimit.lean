module

public import UniqueCFT.Entropy.Kosaki.Gram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transfer of physical pairings through finite conditional Gram sums.
The number of terms is fixed at each accuracy. The observed records, the
auxiliary records and the two-sided Hilbert space may all vary with n. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Filter
open scoped RealInnerProductSpace Topology

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {η M : ℝ}

omit [InnerProductSpace ℝ H] in
theorem energy_approx (hp : ∀ ω, 0 ≤ p ω) (z y : Ω → H) :
    energy p y ≤ 2 * (energy p z + energy p (z - y)) := by
  simp only [energy, ← Finset.sum_add_distrib, Finset.mul_sum, Pi.sub_apply]
  refine Finset.sum_le_sum fun ω _ => ?_
  have h := norm_sub_le (z ω) (z ω - y ω)
  rw [sub_sub_cancel] at h
  have hh : ‖y ω‖ ^ 2 ≤ 2 * (‖z ω‖ ^ 2 + ‖z ω - y ω‖ ^ 2) := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2, sq_nonneg (‖z ω‖ - ‖z ω - y ω‖)]
  linarith only [mul_le_mul_of_nonneg_left hh (hp ω)]

theorem weightedPair_normalized_error (hp : ∀ ω, 0 ≤ p ω)
    {X : H →L[ℝ] H} (hX : ‖X‖ ≤ M) {z y : Ω → H} (hz : energy p z ≤ 1)
    (hη : 0 < η) (hη' : η ≤ 1) (he : energy p (z - y) ≤ η ^ 2) :
    dist (weightedPair p X z z) (weightedPair p X y y) ≤ 3 * M * η := by
  have h₁ : Real.sqrt (energy p z) ≤ 1 := Real.sqrt_le_iff.mpr ⟨one_pos.le, by simpa⟩
  have h₂ : Real.sqrt (energy p y) ≤ 2 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by norm_num, by linarith [energy_approx hp z y, pow_le_one₀ hη.le hη' (n := 2)]⟩
  have h₃ := Real.sqrt_le_iff.mpr ⟨hη.le, he⟩
  have hM := (norm_nonneg _).trans hX
  rw [Real.dist_eq]
  refine (weightedPair_error p hp X z y).trans ?_
  calc
    _ ≤ M * η * 3 := mul_le_mul (mul_le_mul hX h₃ (Real.sqrt_nonneg _) hM)
      (by linarith) (by positivity) (by positivity)
    _ = _ := by ring

end

variable {B R H : ℕ → Type*} [∀ n, Fintype (B n)] [∀ n, Fintype (R n)]
    [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℝ (H n)]
    {p : ∀ n, B n × R n → ℝ} {X : ∀ n, H n →L[ℝ] H n}
    {z : ∀ n, B n × R n → H n} {m : ℕ} {M : ℝ}

/-- One finite collection of scalar matrix elements at a fixed accuracy. -/
structure GramApproximation (p : ∀ n, B n × R n → ℝ)
    (X : ∀ n, H n →L[ℝ] H n) (m : ℕ) where
  P : ∀ n, B n → H n →ₗ[ℝ] H n
  symmetric : ∀ n b u v, ⟪P n b u, v⟫ = ⟪u, P n b v⟫
  project : ∀ n b u, P n b (P n b u) = P n b u
  commute : ∀ n b u, P n b (X n u) = X n (P n b u)
  h : ∀ n, Fin m → R n → ℝ
  ξ : ∀ n, Fin m → H n
  entry : Fin m → Fin m → ℝ
  pairing : ∀ i j, Tendsto
    (fun n => ⟪ξ n i, X n (gramAction (p n) (P n) (h n) i j (ξ n j))⟫)
      atTop (𝓝 (entry i j))

namespace GramApproximation

def vector (A : GramApproximation p X m) (n : ℕ) :=
  gramVector (A.P n) (A.h n) (A.ξ n)

def total (A : GramApproximation p X m) := ∑ i, ∑ j, A.entry i j

theorem tendsto (A : GramApproximation p X m) :
    Tendsto (fun n => weightedPair (p n) (X n) (A.vector n) (A.vector n))
      atTop (𝓝 A.total) := by
  refine (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    A.pairing i j).congr fun n => ?_
  exact (weightedPair_gram (p n) (A.P n) (A.symmetric n) (A.project n)
    (A.h n) (A.ξ n) (X n) (A.commute n)).symm

theorem eventually_dist (A : GramApproximation p X m) (hp : ∀ n ω, 0 ≤ p n ω)
    (hX : ∀ n, ‖X n‖ ≤ M) (hz : ∀ n, energy (p n) (z n) ≤ 1)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1)
    (he : ∀ᶠ n in atTop, energy (p n) (z n - A.vector n) ≤ η ^ 2) :
    ∀ᶠ n in atTop, dist (weightedPair (p n) (X n) (z n) (z n)) A.total < (3 * M + 1) * η := by
  filter_upwards [he, Metric.tendsto_nhds.mp A.tendsto η hη] with n hn hnear
  have h := weightedPair_normalized_error (hp n) (hX n) (hz n) hη hη' hn
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt h hnear).trans_eq (by ring))

end GramApproximation

/-- Existence of a weak pairing limit from arbitrarily accurate finite
Gram sums. This does not presuppose an extension of the joint state. -/
theorem exists_limit_of_gram (hp : ∀ n ω, 0 ≤ p n ω)
    (hX : ∀ n, ‖X n‖ ≤ M) (hz : ∀ n, energy (p n) (z n) ≤ 1)
    (ha : ∀ η : ℝ, 0 < η → ∃ m, ∃ A : GramApproximation p X m,
      ∀ᶠ n in atTop, energy (p n) (z n - A.vector n) ≤ η ^ 2) :
    ∃ q : ℝ, Tendsto (fun n => weightedPair (p n) (X n) (z n) (z n)) atTop (𝓝 q) := by
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  have hM := (norm_nonneg _).trans (hX 0)
  let η := min 1 (ε / (2 * (3 * M + 1)))
  have hη : 0 < η := by unfold η; positivity
  have he : (3 * M + 1) * η ≤ ε / 2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2 * (3 * M + 1))).mp
      (min_le_right 1 (ε / (2 * (3 * M + 1))))
    unfold η
    linarith only [hh]
  obtain ⟨m, A, h⟩ := ha η hη
  obtain ⟨N, hN⟩ := eventually_atTop.mp (A.eventually_dist hp hX hz hη (min_le_left _ _) h)
  refine ⟨N, fun i hi j hj => ?_⟩
  have hh := dist_triangle_right (weightedPair (p i) (X i) (z i) (z i))
    (weightedPair (p j) (X j) (z j) (z j)) A.total
  exact hh.trans_lt (by linarith only [hN i hi, hN j hj, he])

/-- Identification with a prescribed limiting pairing. Only a finite
number of strong vector comparisons is needed at each accuracy. -/
theorem tendsto_of_gram (hp : ∀ n ω, 0 ≤ p n ω)
    (hX : ∀ n, ‖X n‖ ≤ M) (hz : ∀ n, energy (p n) (z n) ≤ 1) {q : ℝ}
    (ha : ∀ η : ℝ, 0 < η → ∃ m, ∃ A : GramApproximation p X m,
      (∀ᶠ n in atTop, energy (p n) (z n - A.vector n) ≤ η ^ 2) ∧ dist A.total q ≤ η) :
    Tendsto (fun n => weightedPair (p n) (X n) (z n) (z n)) atTop (𝓝 q) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hM := (norm_nonneg _).trans (hX 0)
  let η := min 1 (ε / (3 * M + 2))
  have hη : 0 < η := by unfold η; positivity
  have he : (3 * M + 2) * η ≤ ε :=
    (le_div_iff₀' (by positivity : 0 < 3 * M + 2)).mp (min_le_right _ _)
  obtain ⟨m, A, h, hq⟩ := ha η hη
  filter_upwards [A.eventually_dist hp hX hz hη (min_le_left _ _) h] with n hn
  exact (dist_triangle _ A.total q).trans_lt (by linarith only [hn, hq, he])

end UniqueCFT.Entropy.Kosaki
end
