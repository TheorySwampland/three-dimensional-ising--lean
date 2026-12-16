module

public import UniqueCFT.Lattice.Transfer.Prediction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Conditional prediction on the limiting field through a fixed disk
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Transfer

open MeasureTheory Filter Metric Entropy Entropy.Kosaki Mixing Narrow.Germ
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {s D : ℝ} {V : Set (Point 2)} {T S : ℕ → Finset Site}

def positiveClosed : Set (Point 2) := {x | 0 ≤ x 0}

/-- The disk can be chosen at a fixed physical radius for each target
accuracy. In particular its lattice shape does not depend on either
finite observation. -/
theorem Realization.disk_prediction_limit (r : Realization ν p a μ)
    (q : Narrow.Power) (hs : 0 < s) (hD : 0 < D) (hsmall : 3 * (q.b : ℝ) * s ≤ D)
    (hS : ∀ n, ∀ i ∈ S n, latticePoint (a n) i ∈ positiveClosed)
    (hT : ∀ n, ∀ i ∈ T n, latticePoint (a n) i ∈ lower)
    (hn : ∀ n, ∀ i ∈ S n, ‖latticePoint (a n) i‖ ≤ s)
    {F G : ℕ → SpinConfiguration → ℝ} (lf : ∀ n, SpinLocal (S n) (F n))
    (lg : ∀ n, SpinLocal (T n) (G n))
    {u v : ℕ → Lp ℝ 2 (Coupling.law μ)} {x y : Lp ℝ 2 μ.toMeasure}
    (hu : ∀ n, u n =ᵐ[Coupling.law μ] fun ω => F n (r.spin n ω))
    (hv : ∀ n, v n =ᵐ[Coupling.law μ] fun ω => G n (r.spin n ω))
    (hx : Tendsto u atTop (𝓝 (bulkMap μ x))) (hy : Tendsto v atTop (𝓝 (bulkMap μ y))) :
    dist x ((germSpace μ Set.univ).starProjection x) ^ 2 ≤
      (1 + q.C * (3*s / D) ^ q.α) * dist x y ^ 2 := by
  let R := 2*(D+s)
  let W := closedBall (0 : ℂ) R
  let Q := germSpace μ W
  let A n := diskRecord (r.limit.1.1 n) R
  have hlim : GermLimit (bulkMap μ) Q (fun n => spinSpace (r.measure n) (A n)) :=
    r.germ_limit isBounded_closedBall isClosed_closedBall (Narrow.CurveCover.sphere 0 R)
      frontier_closedBall_subset_sphere sphere_subset_closedBall
      (tracks_planeRecord isBounded_closedBall r.limit.1 _)
  have h₁ := (hx.dist (hlim hx)).pow 2
  have h₂ := ((hx.dist hy).pow 2).const_mul (1 + q.C * (3*s / D) ^ q.α)
  rw [LinearIsometry.dist_map] at h₁ h₂
  have hnear : Q.starProjection x ∈ germSpace μ Set.univ :=
    (lpMeas_mono _ (Coupling.localGerm_le_globalGerm W)) (Q.starProjection_apply_mem x)
  have hbest := projection_best x hnear
  rw [dist_comm _ x, dist_comm (Q.starProjection x) x] at hbest
  refine (pow_le_pow_left₀ dist_nonneg hbest 2).trans (le_of_tendsto_of_tendsto h₁ h₂ ?_)
  filter_upwards [r.limit.1.2.eventually_le_const hs] with n he
  have ha := r.limit.1.1 n
  refine disk_prediction q ha he hD hsmall ?_ ?_ (hn n) (r.measure n)
    (lf n) (lg n) (hu n) (hv n)
  · intro i hi
    have h : 0 ≤ a n * (i 0 : ℝ) := hS n _ hi
    exact_mod_cast nonneg_of_mul_nonneg_right h ha
  intro i hi
  have h : a n * (i 0 : ℝ) ≤ 0 := hT n _ hi
  exact_mod_cast nonpos_of_mul_nonpos_right h ha

/-- Compact cylinders whose tests are confined to the stated region. -/
def cylinderSet (μ : FieldLaw) (V : Set (Point 2)) : Set (Lp ℝ 2 μ.toMeasure) :=
  {x | ∃ (k : ℕ) (f : Fin k → RealTest) (G : (Fin k → ℝ) → ℝ) (C : ℝ),
    (∀ i, HasCompactSupport ⇑(f i) ∧ tsupport ⇑(f i) ⊆ V) ∧
      Continuous G ∧ (∀ y, |G y| ≤ C) ∧ x =ᵐ[μ.toMeasure] cylinderTest f G}

theorem local_cylinder_dense (μ : FieldLaw) (V : Set (Point 2)) :
    (lpMeas ℝ ℝ (Coupling.localField V) 2 μ.toMeasure : Set (Lp ℝ 2 μ.toMeasure)) ⊆
      closure (cylinderSet μ V) := by
  intro x hx
  refine Metric.mem_closure_iff.mpr fun ε he => ?_
  obtain ⟨k, f, G, C, hf, hG, hC, v, hv, hd⟩ := Coupling.exists_cylinder V hx (half_pos he)
  exact ⟨v, ⟨k, f, G, C, hf, hG, hC, hv⟩, hd.trans_lt (half_lt_self he)⟩

theorem Realization.cylinder_best (r : Realization ν p a μ)
    {x y : Lp ℝ 2 μ.toMeasure} (hx : x ∈ cylinderSet μ positiveClosed)
    (hy : y ∈ cylinderSet μ lower) :
    dist x ((germSpace μ Set.univ).starProjection x) ≤ dist x y := by
  obtain ⟨k, f, G, C, hf, hG, hC, hx'⟩ := hx
  obtain ⟨l, g, H, C', hg, hH, hC', hy'⟩ := hy
  let W := ⋃ i, tsupport ⇑(f i)
  have hw : IsCompact W := isCompact_iUnion fun i => (hf i).1
  obtain ⟨s, hs⟩ := hw.isBounded.exists_norm_le
  have hf' (i : Fin k) : HasCompactSupport ⇑(f i) ∧ tsupport ⇑(f i) ⊆ W :=
    ⟨(hf i).1, Set.subset_iUnion (fun j => tsupport ⇑(f j)) i⟩
  obtain ⟨S, F, u, ht, lf, _, hu, hu'⟩ := r.cylinder f hf' hG hC hx'
  obtain ⟨T, G, v, ht', lg, _, hv, hv'⟩ := r.cylinder g hg hH hC' hy'
  have hS (n) (i) (hi : i ∈ S n) : latticePoint (a n) i ∈ positiveClosed := by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (ht n i hi)
    exact (hf j).2 hj
  have hn (n) (i) (hi : i ∈ S n) : ‖latticePoint (a n) i‖ ≤ |s| + 1 :=
    (hs _ (ht n i hi)).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  obtain ⟨q⟩ := Narrow.exists_power ν
  have hh : 0 < |s| + 1 := by positivity
  have hlim := (Coupling.germWidth_tendsto.const_add 1).mul_const (dist x y ^ 2)
  rw [add_zero, one_mul] at hlim
  apply le_of_sq_le_sq _ dist_nonneg
  refine ge_of_tendsto hlim (Eventually.of_forall fun j => ?_)
  obtain ⟨D, hd, hsmall, he⟩ := exists_far_distance q hh (Coupling.germWidth_pos j)
  exact (r.disk_prediction_limit q hh hd hsmall hS ht' hn lf lg hu' hv' hu hv).trans
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl he) (sq_nonneg _))

end UniqueCFT.Transfer
end
