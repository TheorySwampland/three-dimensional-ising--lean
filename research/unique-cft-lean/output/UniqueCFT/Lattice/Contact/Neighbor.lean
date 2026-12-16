module

public import UniqueCFT.Lattice.Contact.Chart
public import UniqueCFT.Lattice.Contact.Peak
public import IsingI.Interior.Definition
import IsingI.Interior
import IsingI.Barrier.GKS
import NonzeroQFT.Griffiths

/-! A short change of parity costs a bounded factor. The comparison
uses a unit separation estimate inside a complete lattice window and
Griffiths' inequality in the full ambient graph. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Contact

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid DSS
open IsingI Harnack BoxHit

variable {V : Type*} [Fintype V] {J : V → V → ℝ} {a : Site → V} {o : Site}
    {s L R : ℕ} {c : ℝ} {ν : CriticalState}

open FiniteSpin in
theorem correlation_triangle (hJ : ∀ i j, 0 ≤ J i j) (x y z : V) :
    correlation J 0 x y * correlation J 0 y z ≤ correlation J 0 x z := by
  let P (i j : V) : V → ℕ := Pi.single i 1 + Pi.single j 1
  let k (e : V × V) := J e.1 e.2
  let E (e : V × V) := P e.1 e.2
  have h₁ (i : V) (σ : V → Bool) : monomial (Pi.single i 1) σ = sgn (σ i) := by
    rw [monomial, Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [sign, sgn]
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
  have hp (i j : V) (σ : V → Bool) : monomial (P i j) σ = sgn (σ i) * sgn (σ j) := by
    simp only [P, monomial_add, h₁]
  have hm (σ : V → Bool) : boltzmann Finset.univ E k σ = mass J 0 σ := by
    simp only [boltzmann, mass, hamiltonian, Fintype.sum_prod_type, k, E, hp,
      Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, mul_assoc]
  have h₂ (σ : V → Bool) :
      monomial (P x y + P y z) σ = sgn (σ x) * sgn (σ z) := by
    rw [monomial_add, hp, hp, mul_assoc, ← mul_assoc (sgn (σ y)), sgn_sq, one_mul]
  have hh := numerator_mul_le Finset.univ E k (fun e _ => hJ e.1 e.2) (P x y) (P y z)
  simp only [numerator, hm, hp, h₂, monomial_zero, mul_one] at hh
  have h0 := part_pos J 0
  rw [correlation, correlation, correlation, average, average, average, div_mul_div_comm,
    div_le_iff₀' (mul_pos h0 h0), mul_assoc, mul_div_cancel₀ _ h0.ne']
  exact hh

/-- The lower comparison on a finite free lattice cube survives any
extra nonnegative bonds outside the window. -/
theorem Intact.lower (H : Intact J a o R) (hJ : ∀ i j, 0 ≤ J i j)
    {x y : Site} (hx : latticeRadius (x - o) ≤ R) (hy : latticeRadius (y - o) ≤ R) :
    G (translate o (box R)) x y ≤ correlation J 0 (a x) (a y) := by
  let T := translate o (box R)
  have hx' : x ∈ T := mem_cube.mpr hx
  have hy' : y ∈ T := mem_cube.mpr hy
  rw [← grid_correlation T ⟨x, hx'⟩ ⟨y, hy'⟩]
  exact Barrier.correlation_le_of_embedding H.embedding (coupling_nonneg _) hJ
    (fun i j => (H.embedding_edge i j).ge) _ _

/-- Comparison with any point at sup-distance at most one, under the
same conditioning-free full-graph law. -/
theorem neighbor_comparison (hJ : ∀ i j, 0 ≤ J i j)
    (hc : 0 < c) (hL : 1 ≤ L) (hi : InteriorLower ν L c)
    (H : Intact J a o ((L + 2) * s)) (hs : 0 < s) (x : V) :
    NeighborComparison (fun y => correlation J 0 x (a y)) o s (c * density ν 1)⁻¹ := by
  intro y hy w hw
  have hh : Intact J a y L := by
    apply H.subcube
    rw [Nat.add_mul]
    have hk := Nat.le_mul_of_pos_right L hs
    omega
  have hsmall := hi (translate y (box L)) y 1 (by decide) (by simp)
    y (mem_cube.mpr (by simp [latticeRadius])) w (mem_cube.mpr (by omega)) 1 (by decide)
    (by omega)
  have hl := hsmall.trans (hh.lower hJ (by simp [latticeRadius]) (hw.trans hL))
  rw [le_inv_mul_iff₀ (mul_pos hc (density_pos ν (show 0 < 1 by decide)))]
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hl (Barrier.correlation_nonneg hJ _ _)).trans
    (correlation_triangle hJ _ _ _)

end UniqueCFT.Contact
end
