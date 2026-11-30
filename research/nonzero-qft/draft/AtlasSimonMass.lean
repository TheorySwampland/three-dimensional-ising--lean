import AtlasSimonFinite
import Code.Sharpness.TildeBc
import NonzeroQFT.BalancedLowerSimon

/-! The Atlas critical Simon boundary mass is the comparator's finite
free-box pair function summed over the same directed boundary edges. -/

noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open StatMech.Ising StatMech.Percolation StatMech.Sharpness

private theorem coordShift_eq_add_signedCoordinateStep (x : Site) (i : Fin 3) (b : Bool) :
    coordShift x i (stepSign b) = x + signedCoordinateStep (i, b) := by
  funext j
  by_cases h : j = i <;> simp [coordShift, signedCoordinateStep, stepSign, h]

theorem atlas_boundaryEdges_eq_signedBoundaryEdges (S : Finset Site) :
    boundaryEdges 3 S = signedBoundaryEdges S := by
  unfold boundaryEdges signedBoundaryEdges
  simp only [coordShift_eq_add_signedCoordinateStep, Finset.univ_product_univ]

theorem atlas_corrOriginInner_eq_boxExpectation (β : ℝ) (n : ℕ) {x : Site}
    (hx : x ∈ box n) :
    corrOriginInner 3 β (box n) x =
      boxExpectation n β .free (fun σ => localSpin .free σ 0 * localSpin .free σ x) := by
  classical
  have h0 : origin 3 ∈ box n := by
    change (0 : Site) ∈ box n
    simp [box, Int.neg_nonpos_of_nonneg (Int.natCast_nonneg n)]
  let a : (box n : Type) := ⟨origin 3, h0⟩
  let b : (box n : Type) := ⟨x, hx⟩
  unfold corrOriginInner
  rw [dite_eq_left h0, dite_eq_left hx]
  change freeCorr 3 β (box n) a b =
    boxExpectation n β .free (fun σ => localSpin .free σ a.val * localSpin .free σ b.val)
  let G := graphS 3 (box n)
  have hG (u v : (box n : Type)) : G.Adj u v ↔ (∑ i, (u.val i - v.val i).natAbs) = 1 :=
    Iff.rfl
  rw [← isingExpectation_pair_eq_boxExpectation G hG β a b]
  by_cases h : a = b
  · rw [h, freeCorr_self, isingExpectation]
    simp only [spin_sq, mul_one, isingProb_sum_eq_one]
  · rw [freeCorr, ite_eq_right h]
    congr 1
    funext σ
    unfold spinProd
    rw [Finset.prod_insert (by simpa using h), Finset.prod_singleton]

/-- Exact normalization of the Atlas finite free-boundary Simon mass. -/
theorem atlas_phiIsing_box_eq_simonBoxMass (β : ℝ) (n : ℕ) :
    phiIsing 3 β (box n) = simonBoxMass (Real.tanh β) β n := by
  rw [phiIsing, simonBoxMass_eq_sum_boundaryEdges, atlas_boundaryEdges_eq_signedBoundaryEdges]
  congr 1
  apply Finset.sum_congr rfl
  intro e he
  apply atlas_corrOriginInner_eq_boxExpectation
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
  exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1

end ConstructiveQFT.Model.Ising3D.ScalingLimit
