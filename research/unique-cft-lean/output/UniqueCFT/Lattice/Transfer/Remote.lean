module

public import UniqueCFT.Lattice.Transfer.Cylinder
public import UniqueCFT.Field.PlaneRemovalCylinder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Distant spin tests are total in the limiting bulk

The time-zero plane is removed from each compactly supported test.
The bound on the approximating observable may depend on the chosen
cylinder but does not depend on the mesh.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Transfer

open MeasureTheory Filter Entropy.Kosaki Mixing Narrow.Germ
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {k : ℕ} {V : Set (Point 2)}

theorem away_plane (hc : IsCompact V) (hv : ∀ x ∈ V, x 0 ≠ 0) :
    ∃ D : ℝ, 0 < D ∧ ∀ x ∈ V, ∀ z : ℂ, D ≤ dist x (lift z) := by
  have h : (0 : ℝ) ∈ ((fun x : Point 2 => x 0) '' V)ᶜ := by
    rintro ⟨x, hx, he⟩
    exact hv x hx he
  obtain ⟨D, hD, hd⟩ := Metric.isOpen_iff.mp
    (hc.image (continuous_apply (0 : Fin 3))).isClosed.isOpen_compl 0 h
  refine ⟨D, hD, fun x hx z => ?_⟩
  have ht : D ≤ dist (x 0) 0 := le_of_not_gt fun he =>
    hd (Metric.mem_ball.mpr he) ⟨x, hx, rfl⟩
  exact ht.trans (dist_le_pi_dist x (lift z) 0)

theorem plane_free_cylinder (hμ : IsSubsequentialScalingLimit ν p a μ)
    (b : Lp ℝ 2 μ.toMeasure) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (f : Fin k → RealTest) (G : (Fin k → ℝ) → ℝ) (C : ℝ),
      (∀ i, HasCompactSupport ⇑(f i) ∧ ∀ x ∈ tsupport ⇑(f i), x 0 ≠ 0) ∧
      Continuous G ∧ (∀ y, |G y| ≤ C) ∧
      ∃ v : Lp ℝ 2 μ.toMeasure, v =ᵐ[μ.toMeasure] cylinderTest f G ∧ dist b v < ε := by
  have h := show 0 < ε / 3 by positivity
  obtain ⟨k, f, G, C, hf, hG, hC, v, hv, hd⟩ := Coupling.exists_cylinder_univ b h
  obtain ⟨g, hg, he⟩ := exists_plane_removal_cylinder hμ f hf G hG hC h
  let F := boundedCylinder g hG hC
  let w := BoundedContinuousFunction.toLp 2 μ.toMeasure ℝ F
  have hw : w =ᵐ[μ.toMeasure] cylinderTest g G :=
    BoundedContinuousFunction.coeFn_toLp 2 μ.toMeasure ℝ F
  refine ⟨k, g, G, C, fun i => ⟨(hg i).1, (hg i).2.2⟩, hG, hC, w, hw, ?_⟩
  have hdist : dist w v ≤ ε / 3 := by
    rw [← sq_le_sq₀ dist_nonneg h.le, dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine le_trans (le_of_eq (integral_congr_ae ?_)) he
    filter_upwards [Lp.coeFn_sub w v, hw, hv] with ω hω hg' hf'
    simp only [hω, Pi.sub_apply, hg', hf', Real.inner_apply, sq, cylinderTest]
  exact (dist_triangle_right _ _ v).trans_lt (by linarith)

namespace Realization

variable (r : Realization ν p a μ)

theorem remote_cylinder (U : Set ℂ) (f : Fin k → RealTest)
    (hf : ∀ i, HasCompactSupport ⇑(f i) ∧ ∀ x ∈ tsupport ⇑(f i), x 0 ≠ 0)
    {G : (Fin k → ℝ) → ℝ} (hG : Continuous G) {C : ℝ} (hC : ∀ y, |G y| ≤ C)
    {v : Lp ℝ 2 μ.toMeasure} (hv : v =ᵐ[μ.toMeasure] cylinderTest f G) :
    v ∈ remote a r.spin U (bulkMap μ) := by
  let W := ⋃ i, tsupport ⇑(f i)
  have hw : IsCompact W := isCompact_iUnion fun i => (hf i).1
  have hf' (i : Fin k) : HasCompactSupport ⇑(f i) ∧ tsupport ⇑(f i) ⊆ W :=
    ⟨(hf i).1, Set.subset_iUnion (fun j => tsupport ⇑(f j)) i⟩
  obtain ⟨D, hD, hd⟩ := away_plane hw (by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact (hf i).2 x hi)
  obtain ⟨T, F, u, ht, hl, hb, hu, he⟩ := r.cylinder f hf' hG hC hv
  let L := |C| + 1
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L, L⁻¹ • v, ?_, (smul_inv_smul₀ hL.ne' v).symm⟩
  refine ⟨D, T, fun n τ => L⁻¹ * F n τ, fun n => L⁻¹ • u n, hD,
    Eventually.of_forall fun n j hj z _ => hd _ (ht n j hj) z,
    fun n x y h => congrArg (L⁻¹ * ·) (hl n x y h), ?_, ?_, ?_⟩
  · intro n τ
    rw [abs_mul, abs_of_pos (inv_pos.mpr hL), inv_mul_le_iff₀ hL, mul_one]
    exact (hb n τ).trans ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
  · rw [map_smul]
    exact hu.const_smul _
  intro n
  filter_upwards [Lp.coeFn_smul L⁻¹ (u n), he n] with ω h₁ h₂
  rw [h₁, Pi.smul_apply, h₂, smul_eq_mul]

theorem dense_remote (U : Set ℂ) : Dense (remote a r.spin U (bulkMap μ)) := by
  refine Metric.dense_iff.mpr fun b ε hε => ?_
  obtain ⟨k, f, G, C, hf, hG, hC, v, hv, hd⟩ := plane_free_cylinder r.limit b hε
  exact ⟨v, Metric.mem_ball.mpr ((dist_comm _ _).trans_lt hd), r.remote_cylinder U f hf hG hC hv⟩

end Realization
end UniqueCFT.Transfer
end
