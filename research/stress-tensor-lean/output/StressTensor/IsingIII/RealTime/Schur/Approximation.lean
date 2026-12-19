module

public import StressTensor.IsingIII.RealTime.Schur.Scale
public import UniqueCFT.Analysis.Modular.Algebra
import Mathlib.Tactic.Module

/-! Bounded self-adjoint approximants in the given von Neumann algebra.
One sequence works simultaneously on every vector of the operator
domain. The entries are obtained from the projection onto each scaled
graph, so invariance under the commutant proves algebra membership. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Schur

open Filter UniqueCFT.Entropy.PulseWord.Algebra
open scoped InnerProductSpace Topology ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {G : Submodule ℂ (Double.Space E)} {x y : E}

namespace SymmetricGraph

variable [CompleteSpace E] {M : VonNeumannAlgebra E} (h : SymmetricGraph G)

/-- Diagonal action of the commutant preserves the given closed graph. -/
def Affiliated (G : Submodule ℂ (Double.Space E)) (M : VonNeumannAlgebra E) : Prop :=
  ∀ T ∈ M.commutant, ∀ z ∈ G, Double.diag T z ∈ G

theorem scaled_affiliated (ha : Affiliated G M) (n : ℕ) : Affiliated (scaled G n) M := by
  intro T hT z hz
  rw [scaled_iff, Double.diag_apply]
  change Double.pair (T z.fst) ((width n)⁻¹ • T z.snd) ∈ G
  rw [← map_smul]
  exact ha T hT _ ((scaled_iff n z).mp hz)

theorem project_commutes (ha : Affiliated G M) (n : ℕ) {T : E →L[ℂ] E} (hT : T ∈ M.commutant) :
    h.project n * Double.diag T = Double.diag T * h.project n := by
  let _ : CompleteSpace (scaled G n) := (h.scaled_closed n).completeSpace_coe
  have hs := scaled_affiliated ha n
  apply ContinuousLinearMap.ext
  intro z
  change (scaled G n).starProjection (Double.diag T z) =
    Double.diag T ((scaled G n).starProjection z)
  apply Submodule.eq_starProjection_of_mem_orthogonal
    (hs T hT _ ((scaled G n).starProjection_apply_mem z))
  rw [← map_sub]
  refine (Submodule.mem_orthogonal _ _).mpr fun w hw => ?_
  rw [← Double.adjoint_pair]
  exact (Submodule.mem_orthogonal _ _).mp (Submodule.sub_starProjection_mem_orthogonal z)
    _ (hs (star T) (star_mem hT) w hw)

theorem entry_mem (ha : Affiliated G M) (n : ℕ) (i j : Bool) :
    Double.entry (h.project n) i j ∈ M := by
  rw [← M.commutant_commutant]
  refine VonNeumannAlgebra.mem_commutant_iff.mpr fun T hT => ?_
  rw [← Double.entry_left, ← Double.entry_right, h.project_commutes ha n hT]

theorem entry_star (n : ℕ) (i j : Bool) :
    star (Double.entry (h.project n) i j) = Double.entry (h.project n) j i := by
  let _ : CompleteSpace (scaled G n) := (h.scaled_closed n).completeSpace_coe
  rw [ContinuousLinearMap.star_eq_adjoint]
  apply ContinuousLinearMap.ext
  intro x
  refine ext_inner_left ℂ fun y => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪Double.proj i (h.project n (Double.put j y)), x⟫_ℂ =
    ⟪y, Double.proj j (h.project n (Double.put i x))⟫_ℂ
  rw [← inner_put, ← put_inner]
  exact Submodule.inner_starProjection_left_eq_right _ _ _

/-- Bounded regularization from the lower left graph entry. -/
def cut (h : SymmetricGraph G) (n : ℕ) : E →L[ℂ] E :=
  (width n)⁻¹ • Double.entry (h.project n) false true

theorem cut_mem (ha : Affiliated G M) (n : ℕ) : h.cut n ∈ M :=
  M.toStarSubalgebra.smul_mem (h.entry_mem ha n _ _) _

theorem cut_apply (hxy : Double.pair x y ∈ G) (n : ℕ) :
    h.cut n x = y - Double.proj false (h.project n (Double.put false y)) := by
  change (width n)⁻¹ • Double.proj false (h.project n (Double.put true x)) = _
  rw [h.project_horizontal hxy, map_sub, map_add, map_smul, map_smul]
  change (width n)⁻¹ • (0 + width n • y - width n • _) = _
  rw [zero_add, ← smul_sub, inv_smul_smul₀ (width_ne n)]

theorem cut_star_apply (hxy : Double.pair x y ∈ G) (n : ℕ) :
    star (h.cut n) x = Double.proj true (h.project n (Double.put true y)) := by
  rw [cut, star_smul, star_inv₀, Complex.star_def, width_real, h.entry_star]
  change (width n)⁻¹ • Double.proj true (h.project n (Double.put false x)) = _
  rw [h.project_vertical hxy, map_smul, inv_smul_smul₀ (width_ne n)]

theorem cut_limit (hxy : Double.pair x y ∈ G) :
    Tendsto (fun n => h.cut n x) atTop (𝓝 y) := by
  have ht := ((Double.proj (H := E) false).continuous.tendsto 0).comp (h.vertical_limit y)
  rw [map_zero] at ht
  simp_rw [h.cut_apply hxy]
  simpa only [Function.comp_apply, sub_zero] using (tendsto_const_nhds (x := y)).sub ht

theorem cut_star_limit (hxy : Double.pair x y ∈ G) :
    Tendsto (fun n => star (h.cut n) x) atTop (𝓝 y) := by
  simp_rw [h.cut_star_apply hxy]
  exact ((Double.proj (H := E) true).continuous.tendsto _).comp (h.horizontal_limit y)

/-- The sequence is independent of the chosen graph vector. -/
def approx (h : SymmetricGraph G) (n : ℕ) : E →L[ℂ] E :=
  (1/2 : ℂ) • (h.cut n + star (h.cut n))

theorem approx_mem (ha : Affiliated G M) (n : ℕ) : h.approx n ∈ M :=
  M.toStarSubalgebra.smul_mem (add_mem (h.cut_mem ha n) (star_mem (h.cut_mem ha n))) _

theorem approx_selfAdjoint (n : ℕ) : IsSelfAdjoint (h.approx n) := by
  rw [IsSelfAdjoint, approx, star_smul, star_add, star_star, add_comm (star _)]
  simp

theorem approx_limit (hxy : Double.pair x y ∈ G) :
    Tendsto (fun n => h.approx n x) atTop (𝓝 y) := by
  have ht := ((h.cut_limit hxy).add (h.cut_star_limit hxy)).const_smul (1/2 : ℂ)
  rw [show (1/2 : ℂ) • (y + y) = y by module] at ht
  exact ht

include h in
/-- Real closed vacuum orbit of this same algebra, for any graph vector. -/
theorem localSpace (ha : Affiliated G M) (hxy : Double.pair x y ∈ G) :
    y ∈ UniqueCFT.Modular.localSpace M x :=
  (UniqueCFT.Modular.localSpace M x).isClosed.mem_of_tendsto (h.approx_limit hxy)
    (Eventually.of_forall fun n =>
      UniqueCFT.Modular.selfAdjoint_mem (h.approx_mem ha n) (h.approx_selfAdjoint n) x)

end SymmetricGraph
end StressTensor.IsingIII.RealTime.Schur
end
