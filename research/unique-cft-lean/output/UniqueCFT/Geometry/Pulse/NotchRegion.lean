module

public import UniqueCFT.Geometry.Pulse.NotchBox

/-! Exact planar boundary decomposition for a rectangular notch. The
exterior of the core can differ from the opening and the exterior of
the surrounding window only on the horizontal line at height zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.NotchBox

open Set

variable {a L β : ℝ} {i j : Rails a L} {w : NotchInterval i j β} {s : NotchScale w}
    (o : NotchBox s) {z : ℂ}

theorem closed_window : closure o.window =
    {z | z.re ∈ Icc o.left o.right ∧ z.im ∈ Icc 0 o.depth} :=
  closure_rectangle (o.edges.2.1.trans (o.edges.2.2.1.trans o.edges.2.2.2.1))
    (o.heights.1.trans o.heights.2.1)

private theorem closure_subrect {u v p q : ℝ} {A : Set ℂ} (hu : u < v) (hp : p < q)
    (he : {z : ℂ | z.re ∈ Ioo u v ∧ z.im ∈ Ioo p q} ⊆ A)
    (hx : z.re ∈ Icc u v) (hy : z.im ∈ Icc p q) : z ∈ closure A := by
  apply closure_mono he
  change z ∈ closure (Complex.equivRealProdCLM.toHomeomorph ⁻¹' (Ioo u v ×ˢ Ioo p q))
  rw [← Homeomorph.preimage_closure,closure_prod_eq,closure_Ioo hu.ne,closure_Ioo hp.ne]
  exact ⟨hx,hy⟩

theorem closure_left (hz : z ∈ closure o.window) (hx : z.re ≤ o.start) :
    z ∈ closure o.core := by
  rw [o.closed_window] at hz
  refine closure_subrect o.edges.2.1 (o.heights.1.trans o.heights.2.1) ?_
    ⟨hz.1.1,hx⟩ hz.2
  rintro y ⟨⟨hu,hv⟩,hy⟩
  refine ⟨⟨⟨hu,hv.trans (o.edges.2.2.1.trans o.edges.2.2.2.1)⟩,hy⟩,?_⟩
  rw [o.closed_opening]
  exact fun h => hv.not_ge h.1.1

theorem closure_right (hz : z ∈ closure o.window) (hx : o.stop ≤ z.re) :
    z ∈ closure o.core := by
  rw [o.closed_window] at hz
  refine closure_subrect o.edges.2.2.2.1 (o.heights.1.trans o.heights.2.1) ?_
    ⟨hx,hz.1.2⟩ hz.2
  rintro y ⟨⟨hu,hv⟩,hy⟩
  refine ⟨⟨⟨o.edges.2.1.trans (o.edges.2.2.1.trans hu),hv⟩,hy⟩,?_⟩
  rw [o.closed_opening]
  exact fun h => hu.not_ge h.1.2

theorem closure_upper (hz : z ∈ closure o.window) (hy : 2*(s.r*β) ≤ z.im) :
    z ∈ closure o.core := by
  rw [o.closed_window] at hz
  refine closure_subrect (o.edges.2.1.trans (o.edges.2.2.1.trans o.edges.2.2.2.1))
    o.heights.2.1 ?_ hz.1 ⟨hy,hz.2.2⟩
  rintro y ⟨hx,hu,hv⟩
  refine ⟨⟨hx,o.heights.1.trans hu,hv⟩,?_⟩
  rw [o.closed_opening]
  exact fun h => hu.not_ge h.2.2

theorem exterior (hz : z ∈ (closure o.core)ᶜ) (h : z.im ≠ 0) :
    z ∈ (closure o.window)ᶜ ∪ o.opening := by
  by_cases he : z ∈ closure o.window
  · right
    have hp := he
    rw [o.closed_window] at hp
    exact ⟨⟨lt_of_not_ge (fun hx => hz (o.closure_left he hx)),
      lt_of_not_ge (fun hx => hz (o.closure_right he hx))⟩,
      hp.2.1.lt_of_ne h.symm,lt_of_not_ge (fun hy => hz (o.closure_upper he hy))⟩
  · exact .inl he

theorem inner (hz : z ∈ o.window) (hl : z.re ≠ o.start)
    (hr : z.re ≠ o.stop) (hv : z.im ≠ 2*(s.r*β)) : z ∈ o.core ∪ o.opening := by
  by_cases he : z ∈ closure o.opening
  · right
    rw [o.closed_opening] at he
    exact ⟨⟨he.1.1.lt_of_ne hl.symm,he.1.2.lt_of_ne hr⟩,hz.2.1,he.2.2.lt_of_ne hv⟩
  · exact .inl ⟨hz,he⟩

theorem disjoint : Disjoint o.core o.opening :=
  disjoint_left.mpr (fun _ h hx => h.2 (subset_closure hx))

end UniqueCFT.Geometry.Pulse.NotchBox
end
