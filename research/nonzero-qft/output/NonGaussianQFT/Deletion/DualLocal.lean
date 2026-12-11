module

public import NonGaussianQFT.Deletion.Finite

/-! A variance-nonincreasing extension can be localized to the surviving sites
and their neighbors by leaving the disconnected exterior undeleted. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E)

/-- With no edges between the two regions, the second region contributes
only its sourceless partition factor to a source in the first. -/
theorem Z_union_of_no_crossing {D R : Finset V} {p : Source V} (hdis : Disjoint D R)
    (he : g.edges (D ∪ R) ⊆ g.edges D ∪ g.edges R) (hp : SupportedIn p D) :
    g.Z (D ∪ R) p = g.Z D p * g.Z R 0 := by
  have h := g.sum_mass_split hdis hp (supportedIn_zero R) (fun _ _ => 1)
  simp only [add_zero, mul_one] at h
  refine Eq.trans ?_ (h.trans ?_)
  · apply Finset.sum_congr rfl
    intro n _
    by_cases hn : g.mass (D ∪ R) p n = 0
    · simp [hn]
    · simp [(g.occupied_subset_of_mass_ne_zero hn).trans he]
  · unfold Z
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]

/-- Covariances restricted to a disconnected subgraph are unchanged by the
presence of other components. -/
theorem corr_union_of_no_crossing {D R : Finset V} (hdis : Disjoint D R)
    (he : g.edges (D ∪ R) ⊆ g.edges D ∪ g.edges R) {x y : V} (hx : x ∈ D) (hy : y ∈ D) :
    g.corr (D ∪ R) x y = g.corr D x y := by
  rw [corr, g.Z_union_of_no_crossing hdis he (supportedIn_pair hx hy),
    g.Z_union_of_no_crossing hdis he (supportedIn_zero D), corr]
  exact mul_div_mul_right _ _ (g.Z_pos R).ne'

private theorem edges_no_crossing {D K : Finset V}
    (hl : ∀ e, g.left e ∈ D → g.right e ∈ K)
    (hr : ∀ e, g.right e ∈ D → g.left e ∈ K) :
    g.edges (D ∪ (Finset.univ \ K)) ⊆ g.edges D ∪ g.edges (Finset.univ \ K) := by
  intro e he
  obtain ⟨h₁, h₂⟩ := g.mem_edges.mp he
  rcases Finset.mem_union.mp h₁ with hlD | hlR <;> rcases Finset.mem_union.mp h₂ with hrD | hrR
  · exact Finset.mem_union_left _ (g.mem_edges.mpr ⟨hlD, hrD⟩)
  · exact ((Finset.mem_sdiff.mp hrR).2 (hl e hlD)).elim
  · exact ((Finset.mem_sdiff.mp hlR).2 (hr e hrD)).elim
  · exact Finset.mem_union_right _ (g.mem_edges.mpr ⟨hlR, hrR⟩)

/-- A test supported on D extends without increasing variance, using only
vertices of D and a surrounding region containing its nearest neighbors. -/
theorem exists_local_extension
    {D K : Finset V} (hDK : D ⊆ K)
    (hl : ∀ e, g.left e ∈ D → g.right e ∈ K)
    (hr : ∀ e, g.right e ∈ D → g.left e ∈ K) (u : V → ℝ) :
    ∃ w : V → ℝ, (∀ x ∈ D, w x = u x) ∧ (∀ x ∉ K, w x = 0) ∧
      (∑ x, ∑ y, w x * w y * g.corr Finset.univ x y) ≤
        ∑ x, ∑ y, u x * u y * g.corrIn D x y := by
  let R := Finset.univ \ K
  have hdis : Disjoint D R :=
    Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hy).2 (hDK hx)
  have he := g.edges_no_crossing hl hr
  let a (x : V) := if x ∈ D then u x else 0
  obtain ⟨w, hw, _, hvar⟩ := g.exists_variance_extension (Finset.subset_univ (D ∪ R)) a
  refine ⟨w, ?_, ?_, hvar.trans_eq ?_⟩
  · intro x hx
    rw [hw x (Finset.mem_union_left _ hx)]
    exact ite_eq_left hx
  · intro x hx
    have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
    rw [hw x (Finset.mem_union_right _ hxR)]
    exact ite_eq_right (fun hd => hx (hDK hd))
  · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hx : x ∈ D
    · by_cases hy : y ∈ D
      · simp [a, hx, hy, corrIn, g.corr_union_of_no_crossing hdis he hx hy]
      · simp [a, hy, corrIn]
    · simp [a, hx, corrIn]

end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph
end
