module

public import NonGaussianQFT.Current.Mark

/-! The vacuum partition sums of induced subgraphs determine the mass of
each possible set of components disclosed by a fixed collection of marks. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent

/-- Uniqueness in the marked-component partition identity. Isolate the term
with no remaining vertices and use the identities on strict subdomains. -/
theorem markBlock_unique {V : Type} [DecidableEq V] {W U : Finset V}
    (Z B B' : Finset V → ℝ) (hw : W ⊆ U) (hz : 0 < Z ∅)
    (hB : ∀ T ⊆ U, W ⊆ T →
      (∑ S ∈ T.powerset with W ⊆ S, B S * Z (T \ S) ^ 2) = Z T ^ 2)
    (hB' : ∀ T ⊆ U, W ⊆ T →
      (∑ S ∈ T.powerset with W ⊆ S, B' S * Z (T \ S) ^ 2) = Z T ^ 2) :
    B U = B' U := by
  suffices ∀ T ⊆ U, W ⊆ T → B T = B' T from this U (Finset.Subset.refl _) hw
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro hT hwT
    let A := T.powerset.filter fun S => W ⊆ S
    have ht : T ∈ A := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), hwT⟩
    have herase : (∑ S ∈ A.erase T, B S * Z (T \ S) ^ 2) =
        ∑ S ∈ A.erase T, B' S * Z (T \ S) ^ 2 := by
      refine Finset.sum_congr rfl fun S hS => ?_
      obtain ⟨hne, hs⟩ := Finset.mem_erase.mp hS
      obtain ⟨hs', hwS⟩ := Finset.mem_filter.mp hs
      have hST := Finset.mem_powerset.mp hs'
      rw [ih S (Finset.ssubset_iff_subset_ne.mpr ⟨hST, hne⟩) (hST.trans hT) hwS]
    have he := (hB T hT hwT).trans (hB' T hT hwT).symm
    rw [← Finset.add_sum_erase A _ ht, ← Finset.add_sum_erase A (fun S => B' S * Z (T \ S) ^ 2) ht,
      herase, Finset.sdiff_self] at he
    exact mul_right_cancel₀ (pow_ne_zero _ hz.ne') (add_right_cancel he)

/-- The mass of a disclosure depends on the graph only through its vacuum
partition sums on subdomains. The two graphs may use different edge labels. -/
theorem Graph.markBlock_eq_of_Z {V E E' : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
    (g : Graph V E) (g' : Graph V E') {U W : Finset V}
    (hw : W ⊆ U) (hZ : ∀ T ⊆ U, g.Z T 0 = g'.Z T 0) :
    g.markBlock U W = g'.markBlock U W := by
  refine markBlock_unique (fun T => g.Z T 0) (fun T => g.markBlock T W)
    (fun T => g'.markBlock T W) hw (g.Z_pos _) (fun T _ h => g.sum_markBlock T W h) ?_
  intro T hT hwT
  rw [hZ T hT, ← g'.sum_markBlock T W hwT]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [hZ _ (Finset.sdiff_subset.trans hT)]

end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent
