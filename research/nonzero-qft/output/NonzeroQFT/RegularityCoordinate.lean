module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite coordinate paths built from translations of ordered suffixes. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- Translate coordinate `i` of each label whose rank is at least `k`. -/
def configurationSuffixShift {n d : ℕ} (rank : Fin n ≃ Fin n) (i : Fin d)
    (k : ℕ) (t : ℝ) (x : Fin n → Fin d → ℝ) : Fin n → Fin d → ℝ :=
  fun a j => if j = i ∧ k ≤ (rank a).val then x a j + t else x a j

private theorem abs_coordinate_sub_le_dist {n d : ℕ} (x y : Fin n → Fin d → ℝ)
    (a : Fin n) (i : Fin d) : |x a i - y a i| ≤ dist x y := by
  rw [← Real.dist_eq]
  exact (dist_le_pi_dist (x a) (y a) i).trans (dist_le_pi_dist x y a)

private theorem configuration_dist_lt_iff {n d : ℕ} {x y : Fin n → Fin d → ℝ}
    {r : ℝ} (hr : 0 < r) : dist x y < r ↔ ∀ a i, |x a i - y a i| < r := by
  rw [dist_pi_lt_iff hr]
  simp only [dist_pi_lt_iff hr, Real.dist_eq]

/-- The coordinate displacement of the most recently settled label. Before any
label is settled, the displacement is zero. -/
private def suffixOffset {n : ℕ} (rank : Fin n ≃ Fin n) (delta : Fin n → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => if hk : k < n then delta (rank.symm ⟨k, hk⟩) else 0

private theorem abs_suffixOffset_le {n : ℕ} (rank : Fin n ≃ Fin n) (delta : Fin n → ℝ)
    {D : ℝ} (hD : 0 ≤ D) (hdelta : ∀ a, |delta a| ≤ D) (k : ℕ) :
    |suffixOffset rank delta k| ≤ D := by
  cases k with
  | zero => simpa [suffixOffset] using hD
  | succ k =>
    by_cases hk : k < n
    · simpa [suffixOffset, hk] using hdelta (rank.symm ⟨k, hk⟩)
    · simpa [suffixOffset, hk] using hD

private theorem dist_le_of_configurationSuffixShift_coordinate {n d : ℕ}
    (F : (Fin n → Fin d → ℝ) → ℝ) (rank : Fin n ≃ Fin n) (i : Fin d)
    {center : Fin n → Fin d → ℝ} {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hF : ∀ k < n, ∀ z ∈ Metric.ball center R, ∀ t : ℝ, |t| < R →
      |F (configurationSuffixShift rank i k t z) - F z| ≤ C * |t|)
    {x y : Fin n → Fin d → ℝ} (hx : x ∈ Metric.ball center (R / 4))
    (hy : y ∈ Metric.ball center (R / 4)) (hxy : ∀ a j, j ≠ i → x a j = y a j) :
    dist (F x) (F y) ≤ (2 * (n : ℝ) * C) * dist x y := by
  let offset := suffixOffset rank (fun a => y a i - x a i)
  let path (k : ℕ) (a : Fin n) (j : Fin d) : ℝ :=
    if j = i then x a j + offset (min ((rank a).val + 1) k) else x a j
  have hoffset (k : ℕ) : |offset k| ≤ dist y x :=
    abs_suffixOffset_le _ _ dist_nonneg (fun a => abs_coordinate_sub_le_dist y x a i) k
  have hclose : dist y x < R / 2 := by
    calc
      dist y x ≤ dist y center + dist center x := dist_triangle _ _ _
      _ < R / 2 := by rw [dist_comm center x]; linarith [Metric.mem_ball.mp hx, Metric.mem_ball.mp hy]
  have hstart : path 0 = x := by
    funext a j
    simp [path, offset, suffixOffset]
  have hfinish : path n = y := by
    funext a j
    by_cases hji : j = i
    · subst j
      have hrank : (⟨(rank a).val, (rank a).isLt⟩ : Fin n) = rank a := rfl
      simp [path, offset, suffixOffset, (rank a).isLt, hrank]
    · simpa [path, hji] using hxy a j hji
  have hball (k : ℕ) : path k ∈ Metric.ball center R := by
    have hmove : dist (path k) x ≤ dist y x := by
      refine (dist_pi_le_iff dist_nonneg).2 fun a =>
        (dist_pi_le_iff dist_nonneg).2 fun j => ?_
      by_cases hji : j = i
      · simpa [path, hji, Real.dist_eq] using hoffset (min ((rank a).val + 1) k)
      · simp [path, hji, dist_nonneg]
    refine Metric.mem_ball.mpr ((dist_triangle (path k) x center).trans_lt ?_)
    linarith [Metric.mem_ball.mp hx]
  have hstep (k : ℕ) :
      path (k + 1) = configurationSuffixShift rank i k (offset (k + 1) - offset k) (path k) := by
    funext a j
    by_cases hji : j = i
    · by_cases hka : k ≤ (rank a).val
      · have hle₀ : k ≤ (rank a).val + 1 := by omega
        have hle₁ : k + 1 ≤ (rank a).val + 1 := by omega
        simp only [configurationSuffixShift, hji, hka, and_self, ite_true, path,
          min_eq_right hle₀, min_eq_right hle₁]
        ring
      · have hle₀ : (rank a).val + 1 ≤ k := by omega
        have hle₁ : (rank a).val + 1 ≤ k + 1 := by omega
        simp [configurationSuffixShift, hji, hka, path, min_eq_left hle₀, min_eq_left hle₁]
    · simp [configurationSuffixShift, hji, path]
  have hdiff (k : ℕ) : |offset (k + 1) - offset k| ≤ 2 * dist y x :=
    (abs_sub _ _).trans (by linarith [hoffset k, hoffset (k + 1)])
  have hbound := dist_le_range_sum_of_dist_le (f := fun k => F (path k)) n
    (d := fun _ => C * (2 * dist y x)) (fun {k} hk => by
      have ht : |offset (k + 1) - offset k| < R := (hdiff k).trans_lt (by linarith)
      rw [dist_comm, Real.dist_eq, hstep]
      exact (hF k hk (path k) (hball k) _ ht).trans (mul_le_mul_of_nonneg_left (hdiff k) hC))
  rw [hstart, hfinish, Finset.sum_const, Finset.card_range, nsmul_eq_mul, dist_comm y x] at hbound
  calc
    dist (F x) (F y) ≤ (n : ℝ) * (C * (2 * dist x y)) := hbound
    _ = (2 * (n : ℝ) * C) * dist x y := by ring

/-- Common local bounds for all coordinate suffix shifts imply a Lipschitz bound
on the smaller configuration ball. The ordering of the labels may vary across
coordinates. The radius ensures that the intermediate configurations and shift
sizes stay within the range of the local bounds. -/
theorem dist_le_of_configurationSuffixShift {n d : ℕ}
    (F : (Fin n → Fin d → ℝ) → ℝ) (rank : Fin d → (Fin n ≃ Fin n))
    {center : Fin n → Fin d → ℝ} {R C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hF : ∀ i (k : ℕ), k < n → ∀ z ∈ Metric.ball center R, ∀ t : ℝ, |t| < R →
      |F (configurationSuffixShift (rank i) i k t z) - F z| ≤ C * |t|)
    {x y : Fin n → Fin d → ℝ} (hx : x ∈ Metric.ball center (R / 4))
    (hy : y ∈ Metric.ball center (R / 4)) :
    dist (F x) (F y) ≤ (2 * (d : ℝ) * (n : ℝ) * C) * dist x y := by
  let path (k : ℕ) (a : Fin n) (i : Fin d) : ℝ := if i.val < k then y a i else x a i
  have hstart : path 0 = x := by
    funext a i
    simp [path]
  have hfinish : path d = y := by
    funext a i
    simp [path, i.isLt]
  have hball (k : ℕ) : path k ∈ Metric.ball center (R / 4) := by
    have hR' : 0 < R / 4 := by positivity
    refine (configuration_dist_lt_iff hR').2 fun a i => ?_
    by_cases hi : i.val < k
    · simpa [path, hi] using (configuration_dist_lt_iff hR').1 hy a i
    · simpa [path, hi] using (configuration_dist_lt_iff hR').1 hx a i
  have hsame (k : ℕ) (hk : k < d) (a : Fin n) (i : Fin d) (hi : i ≠ ⟨k, hk⟩) :
      path k a i = path (k + 1) a i := by
    simp only [path]
    have hne : i.val ≠ k := fun h => hi (Fin.ext h)
    simp only [show i.val < k + 1 ↔ i.val < k by omega]
  have hdist (k : ℕ) : dist (path k) (path (k + 1)) ≤ dist x y := by
    refine (dist_pi_le_iff dist_nonneg).2 fun a => (dist_pi_le_iff dist_nonneg).2 fun i => ?_
    by_cases hi : i.val < k
    · simp [path, hi, show i.val < k + 1 by omega, dist_nonneg]
    · by_cases hnext : i.val < k + 1
      · simpa [path, hi, hnext, Real.dist_eq] using abs_coordinate_sub_le_dist x y a i
      · simp [path, hi, hnext, dist_nonneg]
  have hcoeff : 0 ≤ 2 * (n : ℝ) * C := by positivity
  have hbound := dist_le_range_sum_of_dist_le (f := fun k => F (path k)) d
    (d := fun _ => (2 * (n : ℝ) * C) * dist x y) (fun {k} hk =>
      (dist_le_of_configurationSuffixShift_coordinate F (rank ⟨k,hk⟩) ⟨k,hk⟩ hR hC
        (hF ⟨k,hk⟩) (hball k) (hball (k + 1)) (hsame k hk)).trans
        (mul_le_mul_of_nonneg_left (hdist k) hcoeff))
  rw [hstart, hfinish, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hbound
  calc
    dist (F x) (F y) ≤ (d : ℝ) * ((2 * (n : ℝ) * C) * dist x y) := hbound
    _ = (2 * (d : ℝ) * (n : ℝ) * C) * dist x y := by ring

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
