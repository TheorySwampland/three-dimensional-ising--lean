module

public import UniqueCFT.Lattice.Transfer.Bounded
import UniqueCFT.Lattice.Observation.CellSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniformly discarding the distant part of a finite plane record
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Transfer

open MeasureTheory Filter Metric Entropy Entropy.Kosaki Mixing Narrow.Germ
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Topology Classical

variable {ν : CriticalState} {a : ℕ → ℝ} {s D ε : ℝ} {S T : ℕ → Finset Site}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {σ : ℕ → Ω → SpinConfiguration}

theorem exists_far_distance (q : Narrow.Power) (_hs : 0 < s) (he : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ 3 * (q.b : ℝ) * s ≤ D ∧ q.C * (3 * s / D) ^ q.α ≤ ε := by
  have hα : 0 < q.α := lt_trans (by norm_num) q.hα
  have ht : Tendsto (fun d : ℝ => 3 * s / d) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hh := (ht.rpow_const (p := q.α) (Or.inr hα.le)).const_mul q.C
  rw [Real.zero_rpow hα.ne', mul_zero] at hh
  exact ((eventually_gt_atTop 0).and ((eventually_ge_atTop _).and
    (hh.eventually_le_const he))).exists

def crop (S : Finset Site) (a : ℝ) (m : ℕ) :=
  S.filter (fun i => planePoint a i ∈ closedBall (0 : ℂ) m)

theorem crop_gap {a : ℝ} (ha : 0 < a) {m : ℕ} (hm : 2 * (D + s) ≤ m)
    {S : Finset Site} {i j : Site} (hS : ∀ x ∈ S, x 0 = 0)
    (hi : ‖latticePoint a i‖ ≤ s) (hj : j ∈ S \ crop S a m) :
    D ≤ a * (latticeRadius (j - i) : ℝ) := by
  obtain ⟨hj, hn⟩ := Finset.mem_sdiff.mp hj
  unfold crop at hn
  have hh : (m : ℝ) < dist (planePoint a j) 0 := lt_of_not_ge fun h =>
    hn (Finset.mem_filter.mpr ⟨hj, (mem_closedBall (y := planePoint a j) (x := (0 : ℂ))).mpr h⟩)
  have h := dist_of_lift (planePoint a j) 0
  rw [lift_planePoint a (hS _ hj), show lift 0 = 0 by ext k; fin_cases k <;> simp [lift]] at h
  rw [← Observation.site_distance ha]
  rw [← dist_zero_right] at hi
  linarith only [hm, hh, hi, h, dist_triangle (latticePoint a j) (latticePoint a i) 0]

theorem crop_close (ha : IsVanishingMesh a)
    (hσ : ∀ n, MeasurePreserving (σ n) P ν.val.toMeasure)
    (hS : ∀ᶠ n in atTop, ∀ i ∈ S n, i 0 = 0)
    (hs : 0 < s) (hT : ∀ n, ∀ i ∈ T n, ‖latticePoint (a n) i‖ ≤ s)
    {G : ℕ → SpinConfiguration → ℝ} (lg : ∀ n, SpinLocal (T n) (G n))
    (hg : ∀ n τ, |G n τ| ≤ 1) {u : ℕ → Lp ℝ 2 P}
    (hu : ∀ n, u n =ᵐ[P] fun ω => G n (σ n ω)) (he : 0 < ε) :
    ∀ᶠ m in atTop, ∀ᶠ n in atTop,
      dist ((spinSpace (hσ n) (S n)).starProjection (u n))
        ((spinSpace (hσ n) (crop (S n) (a n) m)).starProjection (u n)) ≤ ε := by
  obtain ⟨q⟩ := Narrow.exists_power ν
  obtain ⟨D, hd, hsmall, herr⟩ := exists_far_distance q hs he
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*(D+s)))]
    with m hm
  filter_upwards [hS, ha.2.eventually_le_const hs] with n hn ht
  let R := crop (S n) (a n) m
  have hnear (i) (hi : i ∈ T n) (j) (hj : j ∈ T n) :
      a n * (latticeRadius (j-i) : ℝ) ≤ 3 * s := by
    rw [← Observation.site_distance (ha.1 n), dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith only [hT n i hi, hT n j hj, hs])
  have hfar (i) (hi : i ∈ T n) (j) (hj : j ∈ S n \ R) :=
    crop_gap (ha.1 n) hm hn (hT n i hi) hj
  have h := q.record_error_far ν R (ha.1 n) ht hd hsmall hnear hfar (lg n) (hg n)
  have hR : R ⊆ S n := Finset.filter_subset _ _
  rw [Finset.union_sdiff_of_subset hR] at h
  rw [← sq_le_sq₀ dist_nonneg he.le, spin_projection_dist_sq (hσ n) _ _ (lg n) (hu n)]
  have := q.hC
  exact h.trans (pow_le_pow_left₀ (by positivity) herr 2)

end UniqueCFT.Transfer
end
