module

public import NonGaussianQFT.Current.ClusterBlock
public import NonGaussianQFT.Current.Connectivity
public import NonGaussianQFT.Current.Split

/-! Factoring the mass at a prescribed component. The same decomposition works
with an arbitrary fixed set of extra occupied edges, allowing its iteration
for the joint component of two currents on different domains. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E)

/-- Restrict the variable edge set `U` to the proposed component `S`, retaining
the fixed edges `W`. The discarded edges may be arbitrary outside `S`, provided
there is no occupied edge of `U` across its boundary. -/
theorem cluster_union_eq_iff_split {S D : Finset V} {x : V} {U W : Finset E}
    (hx : x ∈ S) (hU : U ⊆ g.edges D) :
    g.cluster (U ∪ W) x = S ↔
      U ⊆ g.edges S ∪ g.edges (D \ S) ∧ g.cluster (U ∩ g.edges S ∪ W) x = S := by
  let A := U ∩ g.edges S ∪ W
  have hm : g.cluster A x ⊆ g.cluster (U ∪ W) x :=
    g.cluster_mono (Finset.union_subset_union Finset.inter_subset_left (Finset.Subset.refl W))
  have extend (hs : U ⊆ g.edges S ∪ g.edges (D \ S)) {T : Finset V} (ht : T ⊆ S)
      (hc : ∀ e ∈ A, g.left e ∈ T ↔ g.right e ∈ T) :
      ∀ e ∈ U ∪ W, g.left e ∈ T ↔ g.right e ∈ T := by
    intro e he
    rcases Finset.mem_union.mp he with hu | hw
    · rcases Finset.mem_union.mp (hs hu) with hi | ho
      · exact hc e (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu, hi⟩))
      · obtain ⟨hl, hr⟩ := g.mem_edges.mp ho
        exact iff_of_false (fun hl' => (Finset.mem_sdiff.mp hl).2 (ht hl'))
          (fun hr' => (Finset.mem_sdiff.mp hr).2 (ht hr'))
    · exact hc e (Finset.mem_union_right _ hw)
  constructor
  · intro h
    have hs : U ⊆ g.edges S ∪ g.edges (D \ S) := by
      intro e he
      have hclosed : g.left e ∈ S ↔ g.right e ∈ S := by
        rw [← h]
        exact g.cluster_closed x (Finset.mem_union_left _ he)
      by_cases hl : g.left e ∈ S
      · exact Finset.mem_union_left _ (g.mem_edges.mpr ⟨hl, hclosed.mp hl⟩)
      · obtain ⟨hlD, hrD⟩ := g.mem_edges.mp (hU he)
        exact Finset.mem_union_right _ (g.mem_edges.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hlD, hl⟩, Finset.mem_sdiff.mpr ⟨hrD, mt hclosed.mpr hl⟩⟩)
    have hsub : g.cluster A x ⊆ S := hm.trans (le_of_eq h)
    have hrev := g.cluster_min (g.mem_cluster_self A x)
      (extend hs hsub fun e he => g.cluster_closed x he)
    exact ⟨hs, (hm.antisymm hrev).trans h⟩
  · rintro ⟨hs, ha⟩
    refine Finset.Subset.antisymm (g.cluster_min hx (extend hs (Finset.Subset.refl _) ?_))
      (Finset.Subset.trans (le_of_eq ha.symm) hm)
    intro e he
    rw [← ha]
    exact g.cluster_closed x he

/-- Split a single current in the presence of additional occupied edges `W`.
The exterior current is unconstrained by the component condition. -/
theorem sum_mass_cluster_union {D S : Finset V} {x : V} {p q : Source V}
    (hx : x ∈ S) (hS : S ⊆ D) (hp : SupportedIn p S)
    (hq : SupportedIn q (D \ S)) (W : Finset E) (F : State E → ℝ) :
    (∑ n, g.mass D (p + q) n * (if g.cluster (occupied n ∪ W) x = S then
      F (cut (g.edges (D \ S)) n) else 0)) =
    (∑ n, g.mass S p n * (if g.cluster (occupied n ∪ W) x = S then (1 : ℝ) else 0)) *
      ∑ n, g.mass (D \ S) q n * F n := by
  let H (a b : State E) := if g.cluster (occupied a ∪ W) x = S then F b else 0
  have hsplit := g.sum_mass_split Finset.disjoint_sdiff hp hq H
  rw [Finset.union_sdiff_of_subset hS] at hsplit
  calc
    _ = ∑ n, g.mass D (p + q) n * (if occupied n ⊆ g.edges S ∪ g.edges (D \ S) then
        H (cut (g.edges S) n) (cut (g.edges (D \ S)) n) else 0) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hz : g.mass D (p + q) n = 0
      · simp only [hz, zero_mul]
      simp only [H, occupied_cut,
        g.cluster_union_eq_iff_split hx (g.occupied_subset_of_mass_ne_zero hz), ite_and]
    _ = ∑ a, ∑ b, g.mass S p a * g.mass (D \ S) q b * H a b := hsplit
    _ = _ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      unfold H
      split <;> ring

/-- A specified component of one current factors from every observable of
the induced current on its complement. -/
theorem singleBlock_factor {D S : Finset V} {x : V} {p q : Source V}
    (hx : x ∈ S) (hS : S ⊆ D) (hp : SupportedIn p S)
    (hq : SupportedIn q (D \ S)) (F : State E → ℝ) :
    (∑ n, g.mass D (p + q) n * (if g.cluster (occupied n) x = S then
      F (cut (g.edges (D \ S)) n) else 0)) =
    g.singleBlock S x p * ∑ n, g.mass (D \ S) q n * F n := by
  simpa only [singleBlock, Finset.union_empty] using
    g.sum_mass_cluster_union hx hS hp hq ∅ F

/-- Factor the inner current and interchange the two summations, so that
applying the identity once more factors the other current. -/
private theorem doubleBlock_step {D S : Finset V} {x : V} {q q' : Source V}
    (hx : x ∈ S) (hS : S ⊆ D) (hq : SupportedIn q S) (hq' : SupportedIn q' (D \ S))
    (M : State E → ℝ) :
    (∑ n, ∑ m, M n * g.mass D (q + q') m *
      (if g.cluster (occupied n ∪ occupied m) x = S then (1 : ℝ) else 0)) =
    (∑ m, ∑ n, g.mass S q m * M n *
      (if g.cluster (occupied m ∪ occupied n) x = S then (1 : ℝ) else 0)) *
      g.Z (D \ S) q' := by
  conv_rhs => lhs; rw [Finset.sum_comm]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h := g.sum_mass_cluster_union hx hS hq hq' (occupied n) (fun _ => 1)
  simp only [mul_one] at h
  simp_rw [mul_comm (g.mass S q _) (M n), Finset.union_comm (occupied n), mul_assoc,
    ← Finset.mul_sum]
  rw [h, mul_assoc]
  rfl

/-- Two currents sharing a prescribed joint component have independent
unrestricted exteriors, even if their original domains differ. -/
theorem doubleBlock_factor {D D' S : Finset V} {x : V} {p p' q q' : Source V}
    (hx : x ∈ S) (hS : S ⊆ D) (hS' : S ⊆ D')
    (hp : SupportedIn p S) (hp' : SupportedIn p' (D \ S))
    (hq : SupportedIn q S) (hq' : SupportedIn q' (D' \ S)) :
    (∑ n, ∑ m, g.mass D (p + p') n * g.mass D' (q + q') m *
      (if g.cluster (occupied n ∪ occupied m) x = S then (1 : ℝ) else 0)) =
    g.doubleBlock S x p q * g.Z (D \ S) p' * g.Z (D' \ S) q' := by
  rw [g.doubleBlock_step hx hS' hq hq', g.doubleBlock_step hx hS hp hp']
  rfl

end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph
end
