module

public import QFTInfra.Foundation.Spacetime
public import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Configuration space in three dimensions. Two line segments suffice
to join any two ordered configurations of pairwise distinct points. Their
common endpoint lies on a line with slope outside two finite sets. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTInfra.Foundation

private def lineConfig (n : ℕ) (t : ℝ) : Config 2 n :=
  fun i => ![(i.val : ℝ), (i.val : ℝ) * t, 0]

private def pairSlope {n : ℕ} (x : Config 2 n) (ij : Fin n × Fin n) : ℝ :=
  (x ij.1 1 - x ij.2 1) / (x ij.1 0 - x ij.2 0)

private theorem distinct_segment {n : ℕ} {x : Config 2 n} (hx : Function.Injective x)
    {t : ℝ} (ht : t ∉ Set.range (pairSlope x)) :
    segment ℝ x (lineConfig n t) ⊆ {y | Function.Injective y} := by
  rintro _ ⟨a, b, _, _, hab, rfl⟩
  intro i j hij
  by_contra hne
  have hb : b ≠ 0 := by
    intro hb
    have ha : a = 1 := by simpa [hb] using hab
    exact hne (hx (by simpa [ha, hb] using hij))
  have h0 := congrFun hij 0
  have h1 := congrFun hij 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, lineConfig,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hd : (j.val : ℝ) - i.val ≠ 0 := sub_ne_zero.mpr (by
    exact_mod_cast Fin.val_injective.ne (Ne.symm hne))
  have he : a * (x i 0 - x j 0) = b * ((j.val : ℝ) - i.val) := by linarith only [h0]
  have hp := he.trans_ne (mul_ne_zero hb hd)
  apply ht
  refine ⟨(i, j), ?_⟩
  change (x i 1 - x j 1) / (x i 0 - x j 0) = t
  apply (div_eq_iff (right_ne_zero_of_mul hp)).mpr
  apply mul_left_cancel₀ (left_ne_zero_of_mul hp)
  rw [mul_left_comm a t, he]
  linarith only [h1]

/-- The separated locus is path connected, including in degrees zero and one. -/
theorem isPathConnected_distinct_config (n : ℕ) :
    IsPathConnected {x : Config 2 n | Function.Injective x} := by
  refine isPathConnected_iff.mpr ⟨⟨lineConfig n 0, ?_⟩, ?_⟩
  · intro i j h
    have he : (i.val : ℝ) = j.val := congrFun h 0
    exact Fin.val_injective (by exact_mod_cast he)
  · intro x hx y hy
    obtain ⟨t, ht⟩ := ((Set.finite_range (pairSlope x)).union
      (Set.finite_range (pairSlope y))).exists_notMem
    exact (JoinedIn.of_segment_subset (distinct_segment hx (t := t) (fun h => ht (.inl h)))).trans
      (JoinedIn.of_segment_subset (distinct_segment hy (t := t) (fun h => ht (.inr h)))).symm

/-- Real analytic identities on the separated locus extend between all
orderings of any time projection. -/
theorem isPreconnected_distinct_config (n : ℕ) :
    IsPreconnected {x : Config 2 n | Function.Injective x} :=
  (isPathConnected_distinct_config n).isConnected.isPreconnected

end UniqueCFT
end
