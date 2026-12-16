module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.Ultrafilter

/-!
# A weak limit along finite families of constraints

Take a cluster point of the scalar pairings in a product of compact
intervals. This does not require the observation record to be countably
generated or its Hilbert space to be separable.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.SplitWeight

open Filter Set Submodule
open scoped RealInnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : Type*} {l : Filter ι} [l.NeBot] {w : ι → H} {C : ℝ}

theorem weak_point (l : Filter ι) [l.NeBot] (hw : ∀ i, ‖w i‖ ≤ C) :
    ∃ (u : Ultrafilter ι) (v : H), (u : Filter ι) ≤ l ∧
      ∀ x : H, Tendsto (fun i => ⟪w i,x⟫) (u : Filter ι) (𝓝 ⟪v,x⟫) := by
  let f (i : ι) (x : H) := ⟪w i,x⟫
  let S := univ.pi (fun x : H => Icc (-(C*‖x‖)) (C*‖x‖))
  have hs : IsCompact S := isCompact_univ_pi fun _ => isCompact_Icc
  have hmem : map f l ≤ 𝓟 S := by
    apply le_principal_iff.mpr
    change ∀ᶠ i in l, f i ∈ S
    exact Eventually.of_forall fun i x _ => abs_le.mp
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hw i) (norm_nonneg x)))
  obtain ⟨g,hg,hf⟩ := hs.exists_clusterPt hmem
  obtain ⟨u,hu,ht⟩ := (mapClusterPt_iff_ultrafilter (x := g) (F := l) (u := f)).mp hf
  have ha (x : H) : Tendsto (fun i => ⟪w i,x⟫) (u : Filter ι) (𝓝 (g x)) :=
    tendsto_pi_nhds.mp ht x
  let L : H →ₗ[ℝ] ℝ := {
    toFun := g
    map_add' := fun x y => tendsto_nhds_unique (ha (x+y))
      (by simpa only [inner_add_right] using (ha x).add (ha y))
    map_smul' := fun c x => tendsto_nhds_unique (ha (c • x)) (by
      simpa only [real_inner_smul_right, RingHom.id_apply, smul_eq_mul] using (ha x).const_mul c) }
  have hL (x : H) : ‖L x‖ ≤ C * ‖x‖ := by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr (hg x (mem_univ _))
  refine ⟨u, (InnerProductSpace.toDual ℝ H).symm (L.mkContinuous C hL), hu, fun x => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact ha x

omit [CompleteSpace H] in
theorem weak_mem {N : Submodule ℝ H} [N.HasOrthogonalProjection] {v : H}
    (hw : ∀ i, w i ∈ N)
    (ht : ∀ x : H, Tendsto (fun i => ⟪w i,x⟫) l (𝓝 ⟪v,x⟫)) : v ∈ N := by
  let z := v - N.starProjection v
  have he (x : H) (hx : x ∈ N) : ⟪x,z⟫ = 0 := by
    rw [real_inner_comm]
    exact N.starProjection_inner_eq_zero v x hx
  have hv : ⟪v,z⟫ = 0 := tendsto_nhds_unique (ht z)
    (tendsto_const_nhds.congr fun i => (he _ (hw i)).symm)
  have hz : z = 0 := (inner_self_eq_zero (𝕜 := ℝ)).mp (by
    change ⟪v - N.starProjection v,z⟫ = 0
    rw [inner_sub_left, hv, he _ (N.starProjection_apply_mem _), sub_self])
  exact N.starProjection_eq_self_iff.mp (sub_eq_zero.mp hz).symm

end UniqueCFT.Entropy.Planar.SplitWeight
end
