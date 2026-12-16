module

public import UniqueCFT.Entropy.Mutual.Limit
import Mathlib.Topology.Maps.Proper.Basic

/-! Closedness of product domination in fixed finite dimensions.

The set of normalized positive matrices is compact. Projecting the
closed order relation over the two compact factors lets one retain a
product domination constant in the limit without choosing convergent
dominating states for the original net. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Mutual

open Matrix
open scoped Kronecker MatrixOrder
open Filter
open scoped Matrix.Norms.L2Operator Topology

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem norm_le_one [DecidableEq ι] {A : Matrix ι ι ℝ} (h : A.PosSemidef) (ht : A.trace = 1) :
    ‖A‖ ≤ 1 := by
  have he : ‖A‖ = ‖h.isHermitian.eigenvalues‖ := by
    conv_lhs => arg 1; rw [h.isHermitian.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal,
      RCLike.ofReal_real_eq_id, Function.id_comp]
  rw [he, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg (h.eigenvalues_nonneg i), ← ht, trace_eq h.isHermitian]
  exact Finset.single_le_sum (fun j _ => h.eigenvalues_nonneg j) (Finset.mem_univ i)

/-- Compact set of trace-one positive matrices. -/
def densities (ι : Type*) [Fintype ι] : Set (Matrix ι ι ℝ) :=
  {A | A.PosSemidef ∧ A.trace = 1}

theorem isCompact_densities (ι : Type*) [Fintype ι] : IsCompact (densities ι) := by
  classical
  have ht : Continuous (fun A : Matrix ι ι ℝ => A.trace) := continuous_id.matrix_trace
  have hc : IsClosed (densities ι) := by
    have hp : IsClosed {A : Matrix ι ι ℝ | A.PosSemidef} := by
      simp only [← Matrix.nonneg_iff_posSemidef]
      exact isClosed_le continuous_const continuous_id
    exact hp.inter (isClosed_eq ht continuous_const)
  refine (isCompact_closedBall (0 : Matrix ι ι ℝ) 1).of_isClosed_subset hc ?_
  intro A ha
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_le_one ha.1 ha.2

theorem isClosed_productBound :
    IsClosed {p : Matrix (ι × κ) (ι × κ) ℝ × ℝ | ProductBound p.1 p.2} := by
  let : CompactSpace (densities ι) := isCompact_iff_compactSpace.mp (isCompact_densities ι)
  let : CompactSpace (densities κ) := isCompact_iff_compactSpace.mp (isCompact_densities κ)
  let X := Matrix (ι × κ) (ι × κ) ℝ × ℝ
  let Y := densities ι × densities κ
  have hc : Continuous (fun p : X × Y => p.2.1.val ⊗ₖ p.2.2.val) :=
    continuous_matrix fun i j => (continuous_snd.fst.subtypeVal.matrix_elem i.1 j.1).mul
      (continuous_snd.snd.subtypeVal.matrix_elem i.2 j.2)
  have hs : IsClosed {p : X × Y | p.1.1 ≤ p.1.2 • (p.2.1.val ⊗ₖ p.2.2.val)} :=
    isClosed_le continuous_fst.fst (continuous_fst.snd.smul hc)
  convert isClosedMap_fst_of_compactSpace _ hs using 1
  ext p
  constructor
  · rintro ⟨A, B, ha, hta, hb, htb, h⟩
    exact ⟨(p, ⟨A, ha, hta⟩, ⟨B, hb, htb⟩), h, rfl⟩
  · rintro ⟨⟨q, A, B⟩, h, rfl⟩
    exact ⟨A.val, B.val, A.property.1, A.property.2, B.property.1, B.property.2, h⟩

theorem ProductBound.of_tendsto {α : Type*} {l : Filter α} [l.NeBot]
    {ρ : Matrix (ι × κ) (ι × κ) ℝ} {C : ℝ}
    {M : α → Matrix (ι × κ) (ι × κ) ℝ} {c : α → ℝ}
    (hm : Tendsto M l (𝓝 ρ)) (hc : Tendsto c l (𝓝 C))
    (h : ∀ᶠ i in l, ProductBound (M i) (c i)) : ProductBound ρ C :=
  isClosed_productBound.mem_of_tendsto (hm.prodMk_nhds hc) h

end UniqueCFT.Entropy.Mutual
end
