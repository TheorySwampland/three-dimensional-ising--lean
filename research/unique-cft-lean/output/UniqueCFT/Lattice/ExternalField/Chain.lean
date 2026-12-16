module

public import UniqueCFT.Analysis.OddsGap
public import UniqueCFT.Lattice.ExternalField.Separator

/-!
# Chaining finite Gibbs separators

An ordered family of cuts gives an exact product representation of
the two-block table. The intermediate weights are reciprocal pinned
partition sums. Quantitative estimates are required only at selected
bands, even if other adjacent blocks overlap.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open scoped Classical

variable {V : Type*} [Fintype V] (J : V → V → ℝ) (g : V → ℝ)
    (B : ℕ → Finset V) (m : ℕ)

/-- The two endpoint blocks are related by summing the product of the
successive two-block weights, divided by the internal marginals. -/
theorem blockWeight_eq_kernelChain
    (hsep : ∀ i < m, Separates J (B 0) (B (i + 1)) (B (i + 2))) :
    blockWeight J g (B 0) (B (m + 1)) =
      kernelChain (fun i => ↥(B i) → Bool) (fun i => blockWeight J g (B i) (B (i + 1)))
        (fun i w => (pinnedPart J g (B i) w)⁻¹) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [kernelChain, ← ih (fun i hi => hsep i (Nat.lt_succ_of_lt hi))]
    funext u v
    exact blockWeight_split J g _ _ _ (hsep m (Nat.lt_succ_self m)) u v

/-- An arbitrary nonempty selection of controlled transitions suffices.
Uncontrolled transitions and all real one-site fields are allowed. -/
theorem blockWeight_chain_crossRatioBound
    (hsep : ∀ i < m, Separates J (B 0) (B (i + 1)) (B (i + 2)))
    (I : Finset ℕ) (hne : I.Nonempty) (hI : ∀ i ∈ I, i ≤ m) (d : ℕ → ℝ)
    (hd : ∀ i ∈ I, 0 ≤ d i)
    (h : ∀ i ∈ I, CrossRatioBound (blockWeight J g (B i) (B (i + 1))) (1 + d i)) :
    CrossRatioBound (blockWeight J g (B 0) (B (m + 1))) (1 + ∏ i ∈ I, d i) := by
  rw [blockWeight_eq_kernelChain J g B m hsep]
  exact kernelChain_crossRatioBound_selected _ _ _ m d
    (fun _ _ => blockWeight_nonneg _ _ _ _)
    (fun i _ _ w => (inv_pos.mpr (pinnedPart_pos J g (B i) w)).le) I hne hI hd h

/-- Product control on the endpoint log cross ratio. Only the two
endpoint blocks need to be disjoint for this version. -/
theorem blockWeight_chain_abs_log
    (hsep : ∀ i < m, Separates J (B 0) (B (i + 1)) (B (i + 2)))
    (hend : Disjoint (B 0) (B (m + 1)))
    (I : Finset ℕ) (hne : I.Nonempty) (hI : ∀ i ∈ I, i ≤ m) (d : ℕ → ℝ)
    (hd : ∀ i ∈ I, 0 ≤ d i)
    (h : ∀ i ∈ I, CrossRatioBound (blockWeight J g (B i) (B (i + 1))) (1 + d i))
    (u u' : ↥(B 0) → Bool) (v v' : ↥(B (m + 1)) → Bool) :
    let P := blockWeight J g (B 0) (B (m + 1))
    |Real.log (P u v) + Real.log (P u' v') - Real.log (P u v') - Real.log (P u' v)| ≤
      ∏ i ∈ I, d i :=
  (blockWeight_chain_crossRatioBound J g B m hsep I hne hI d hd h).abs_log_le_excess
    (blockWeight_pos J g _ _ hend) (Finset.prod_nonneg hd) u u' v v'

end UniqueCFT.Mixing
end
