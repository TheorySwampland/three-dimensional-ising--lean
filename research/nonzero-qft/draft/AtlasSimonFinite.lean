import NonzeroQFT.AtlasBoxEdge
import Code.Ising.GKS

/-! The induced finite graph used in the Simon mass has the comparator's
free-box spin expectations. -/

noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open StatMech.Ising

private def inducedBoxBond {n : ℕ} (b : (boxBonds n : Type)) : Sym2 (box n : Type) :=
  s(⟨b.val.1, (mem_boxBonds.mp b.property).1⟩,
    ⟨boxBondTarget b.val, (mem_boxBonds.mp b.property).2⟩)

private theorem inducedBoxBond_injective (n : ℕ) : Function.Injective (@inducedBoxBond n) := by
  intro b c h
  exact Subtype.ext (atlasBoxBond_injective (congrArg (Sym2.map Subtype.val) h))

private theorem inducedBoxBond_sum {n : ℕ} (G : SimpleGraph (box n : Type))
    [DecidableRel G.Adj]
    (hG : ∀ x y : (box n : Type), G.Adj x y ↔ (∑ i, (x.val i - y.val i).natAbs) = 1)
    (F : Sym2 (box n : Type) → ℝ) :
    ∑ e ∈ G.edgeFinset, F e = ∑ b : (boxBonds n : Type), F (inducedBoxBond b) := by
  classical
  have hEdge : G.edgeFinset = Finset.univ.image (@inducedBoxBond n) := by
    ext e
    refine Sym2.inductionOn e fun x y => ?_
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, hG, Finset.mem_image,
      Finset.mem_univ, true_and]
    rw [atlasNearestNeighbour_iff]
    constructor
    · rintro ⟨i, h | h⟩
      · have hb : (x.val, i) ∈ boxBonds n := mem_boxBonds.mpr
          ⟨x.property, by simpa only [boxBondTarget, ← h] using y.property⟩
        refine ⟨⟨(x.val, i), hb⟩, ?_⟩
        exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext rfl, Subtype.ext h.symm⟩)
      · have hb : (y.val, i) ∈ boxBonds n := mem_boxBonds.mpr
          ⟨y.property, by simpa only [boxBondTarget, ← h] using x.property⟩
        refine ⟨⟨(y.val, i), hb⟩, ?_⟩
        exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext rfl, Subtype.ext h.symm⟩)
    · rintro ⟨⟨⟨a, i⟩, ha⟩, h⟩
      rcases Sym2.eq_iff.mp h with ⟨hxa, hya⟩ | ⟨hya, hxa⟩
      · exact ⟨i, Or.inl (by
          have hx := congrArg Subtype.val hxa
          have hy := congrArg Subtype.val hya
          change a = x.val at hx
          change a + Pi.single i 1 = y.val at hy
          rw [hx] at hy
          exact hy.symm)⟩
      · exact ⟨i, Or.inr (by
          have hy := congrArg Subtype.val hya
          have hx := congrArg Subtype.val hxa
          change a = y.val at hy
          change a + Pi.single i 1 = x.val at hx
          rw [hy] at hx
          exact hx.symm)⟩
  rw [hEdge, Finset.sum_image (fun b _ c _ h => inducedBoxBond_injective n h)]

private theorem monomial_single_site {n : ℕ} (a : (box n : Type)) (σ : BoxConfig n) :
    FiniteSpin.monomial (Pi.single a 1) σ = spin σ a := by
  classical
  unfold FiniteSpin.monomial
  rw [Finset.prod_eq_single a]
  · simp [FiniteSpin.sign, spin]
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · simp

private theorem isingWeight_eq_boxBonds {n : ℕ} (G : SimpleGraph (box n : Type))
    [DecidableRel G.Adj]
    (hG : ∀ x y : (box n : Type), G.Adj x y ↔ (∑ i, (x.val i - y.val i).natAbs) = 1)
    (β : ℝ) (σ : BoxConfig n) :
    isingWeight G β 0 σ = FiniteSpin.boltzmann (boxBonds n) (bondExponents n) (fun _ => β) σ := by
  unfold isingWeight hamiltonian FiniteSpin.boltzmann
  rw [zero_mul, sub_zero, neg_mul_neg, inducedBoxBond_sum G hG]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_attach (boxBonds n)]
  apply Finset.sum_congr rfl
  intro b _
  rw [bondExponents_eq_pair b.property, FiniteSpin.monomial_add, monomial_single_site,
    monomial_single_site]
  rfl

/-- The normalized Atlas zero-field expectation on a graph with the induced
nearest-neighbor edges agrees with the comparator pair expectation. -/
theorem isingExpectation_pair_eq_boxExpectation {n : ℕ} (G : SimpleGraph (box n : Type))
    [DecidableRel G.Adj]
    (hG : ∀ x y : (box n : Type), G.Adj x y ↔ (∑ i, (x.val i - y.val i).natAbs) = 1)
    (β : ℝ) (a b : (box n : Type)) :
    isingExpectation G β 0 (fun σ => spin σ a * spin σ b) =
      boxExpectation n β .free (fun σ => localSpin .free σ a.val * localSpin .free σ b.val) := by
  let p : ↥(box n) → ℕ := (Pi.single a 1 : ↥(box n) → ℕ) + (Pi.single b 1 : ↥(box n) → ℕ)
  have hMon (σ : BoxConfig n) : FiniteSpin.monomial p σ = spin σ a * spin σ b := by
    rw [FiniteSpin.monomial_add, monomial_single_site, monomial_single_site]
  rw [← expectation_boxBonds_eq β p _ (fun σ => by
    rw [hMon]
    simp [localSpin, spin, a.property, b.property])]
  unfold isingExpectation isingProb isingZ FiniteSpin.expectation FiniteSpin.numerator
  simp_rw [isingWeight_eq_boxBonds G hG, FiniteSpin.monomial_zero, mul_one, hMon,
    div_mul_eq_mul_div, ← Finset.sum_div]

end ConstructiveQFT.Model.Ising3D.ScalingLimit
