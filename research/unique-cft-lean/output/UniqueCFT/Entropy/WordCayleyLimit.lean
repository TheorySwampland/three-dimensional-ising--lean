module

public import UniqueCFT.Entropy.WordCayley
public import UniqueCFT.Entropy.WordApproximation
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Tactic.Module

/-!
# Unitary approximation

A strongly star-converging sequence with self-adjoint unitary limit can
be replaced by internal unitaries. The normalization is independent of
both the matrix sizes and the vector being tested.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Double

open Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : ℕ → VonNeumannAlgebra H} {a : H →L[ℂ] H} {b : ℕ → H →L[ℂ] H}

theorem clip_limit (hb : ∀ x : H, Tendsto (fun n => b n x) atTop (𝓝 (a x)))
    (hc : ∀ x : H, Tendsto (fun n => star (b n) x) atTop (𝓝 (star a x))) (v : H) :
    Tendsto (fun n => clip (b n) v) atTop (𝓝 (clip a v)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun n => dist_nonneg) (fun n => clip_dist a (b n) v)
  simpa only [dist_self, zero_add] using
    ((hb (base a v)).dist (tendsto_const_nhds (x := a (base a v)))).add
      ((tendsto_const_nhds (x := star a (clip a v))).dist (hc (clip a v)))

theorem base_limit (hb : ∀ x : H, Tendsto (fun n => b n x) atTop (𝓝 (a x)))
    (hc : ∀ x : H, Tendsto (fun n => star (b n) x) atTop (𝓝 (star a x))) (v : H) :
    Tendsto (fun n => base (b n) v) atTop (𝓝 (base a v)) := by
  obtain ⟨K, hk⟩ := banach_steinhaus (g := fun n => star (b n)) (by
    intro x
    obtain ⟨K, hk⟩ := (hc x).norm.bddAbove_range
    exact ⟨K, fun n => hk (Set.mem_range_self n)⟩)
  simp only [base_eq, sub_apply]
  exact tendsto_const_nhds.sub (Approx.product_tendsto hk hc (clip_limit hb hc) v)

theorem cayley_limit (hb : ∀ x : H, Tendsto (fun n => b n x) atTop (𝓝 (a x)))
    (hc : ∀ x : H, Tendsto (fun n => star (b n) x) atTop (𝓝 (star a x))) (v : H) :
    Tendsto (fun n => cayley (b n) v) atTop (𝓝 (cayley a v)) := by
  have hp := clip_limit hb hc v
  have hq := base_limit hb hc v
  exact (hp.add hp).add ((tendsto_const_nhds.sub (hq.add hq)).const_smul Complex.I)

theorem unitary_approx (ha : star a = a) (h₂ : a*a = 1) (hs : ∀ n, b n ∈ S n)
    (hb : ∀ x : H, Tendsto (fun n => b n x) atTop (𝓝 (a x)))
    (hc : ∀ x : H, Tendsto (fun n => star (b n) x) atTop (𝓝 (star a x))) :
    ∃ u : ℕ → unitary (H →L[ℂ] H), (∀ n, (u n).val ∈ S n) ∧
      ∀ x : H, Tendsto (fun n => (u n).val x) atTop (𝓝 (a x)) := by
  let c (n : ℕ) := (1 / 2 : ℝ) • (b n + star (b n))
  have hm (n : ℕ) : c n ∈ S n :=
    Uniform.smul_mem_real (add_mem (hs n) (star_mem (hs n))) _
  have hstar (n : ℕ) : star (c n) = c n := by
    simp only [c, star_smul, star_trivial, star_add, star_star, add_comm]
  have hl (x : H) : Tendsto (fun n => c n x) atTop (𝓝 (a x)) := by
    have h := ((hb x).add (hc x)).const_smul (1 / 2 : ℝ)
    rw [ha, show (1 / 2 : ℝ) • (a x + a x) = a x by module] at h
    exact h
  refine ⟨fun n => ⟨cayley (c n), cayley_unitary (hstar n)⟩,
    fun n => cayley_mem (hm n), fun x => ?_⟩
  have h := cayley_limit hl (by simp only [hstar, ha]; exact hl) x
  rw [cayley_fixed ha h₂] at h
  exact h

end UniqueCFT.Entropy.PulseWord.Algebra.Double
end
