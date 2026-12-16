module

public import UniqueCFT.Entropy.Planar.Matrix.Bounded
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Tactic.Linarith

/-! Strong limits of contractions that stabilize on each matrix column.
The sum of finitely many of the diagonal columns approximates every
vector. No separability assumption is needed in this step. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open Filter
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : VonNeumannAlgebra H}

theorem strong_star_of_pair {f : ℕ → Op H} {a b : Op H}
    (ha : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (a x)))
    (hb : ∀ x, Tendsto (fun n => star (f n) x) atTop (𝓝 (b x))) : star a = b := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  apply tendsto_nhds_unique_of_eventuallyEq ((tendsto_const_nhds (x := x)).inner (𝕜 := ℂ) (ha y))
    ((hb x).inner (𝕜 := ℂ) (tendsto_const_nhds (x := y)))
  exact Eventually.of_forall fun n => by
    change ⟪x, f n y⟫_ℂ = ⟪star (f n) x, y⟫_ℂ
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

namespace CountableUnits

variable (d : CountableUnits S) {f : ℕ → Op H}

omit [CompleteSpace H] in
private theorem close_of_agree {a b : Op H} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    {v x : H} (he : a v = b v) : dist (a x) (b x) ≤ 2 * dist v x := by
  have hal := a.le_of_opNorm_le ha (v - x)
  have hbl := b.le_of_opNorm_le hb (v - x)
  rw [map_sub, one_mul, he] at hal
  rw [map_sub, one_mul] at hbl
  rw [dist_eq_norm, dist_eq_norm]
  rw [← sub_sub_sub_cancel_right (a x) (b x) (b v)]
  apply le_trans (norm_sub_le _ _)
  rw [norm_sub_rev (a x), norm_sub_rev (b x)]
  linarith

theorem strong_exists (hn : ∀ n, ‖f n‖ ≤ 1)
    (hc : ∀ i, ∃ y : Op H, ∀ᶠ n in atTop, f n * d.e i i = y) :
    ∃ a : Op H, ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (a x)) := by
  choose y hy using hc
  have hseq (x : H) : CauchySeq (fun n => f n x) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp (d.total x) (ε/2) (half_pos hε)).exists
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((eventually_all_finset (Finset.range k)).2
      (fun i _ => hy i))
    refine ⟨N, fun n hn' m hm' => ?_⟩
    refine lt_of_le_of_lt (close_of_agree (hn n) (hn m)
      (v := (∑ i ∈ Finset.range k, d.e i i) x) ?_) (by linarith only [hk])
    change (f n * (∑ i ∈ Finset.range k, d.e i i)) x = (f m * (∑ i ∈ Finset.range k, d.e i i)) x
    rw [Finset.mul_sum, Finset.mul_sum]
    exact DFunLike.congr_fun (Finset.sum_congr rfl (fun i hi =>
      (hN n hn' i hi).trans (hN m hm' i hi).symm)) x
  choose g hg using fun x => cauchySeq_tendsto_of_complete (hseq x)
  have hb : Bornology.IsBounded (Set.range f) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hn i
  exact ⟨ContinuousLinearMap.ofTendstoOfBoundedRange g f (tendsto_pi_nhds.mpr hg) hb, hg⟩

theorem strong_column {a b : Op H} {i : ℕ}
    (ht : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (a x)))
    (hc : ∀ᶠ n in atTop, f n * d.e i i = b) : a * d.e i i = b := by
  apply ContinuousLinearMap.ext
  intro x
  apply tendsto_nhds_unique_of_eventuallyEq (ht (d.e i i x)) tendsto_const_nhds
  exact hc.mono fun n h => DFunLike.congr_fun h x

theorem strong_of_columns {a : Op H} (hn : ∀ n, ‖f n‖ ≤ 1)
    (hc : ∀ i, ∀ᶠ n in atTop, f n * d.e i i = a * d.e i i) :
    ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (a x)) := by
  obtain ⟨b, hb⟩ := d.strong_exists hn fun i => ⟨_, hc i⟩
  rwa [← d.ext (a := b) (b := a) fun i => d.strong_column hb (hc i)]

end CountableUnits
end UniqueCFT.Entropy.Planar
end
