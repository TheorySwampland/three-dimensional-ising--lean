module

public import StressTensor.KernelScale.Polarization
public import UniqueCFT.Lattice.Report.Spatial.CubeAction
public import UniqueCFT.Field.Coupling.RigidLaw
public import UniqueCFT.Lattice.Transfer.Cylinder
import UniqueCFT.Lattice.Report.Spatial.Coordinate
import Mathlib.Tactic.Linarith

/-! A coupling need not be equivariant. The exact cubic symmetry of
the critical spin law transports distances to finite cylinders, which
suffices to transport strong convergence on this very same coupling. -/

@[expose] public section
noncomputable section
namespace StressTensor.KernelScale

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Transfer UniqueCFT.Coupling UniqueCFT.Mixing
open UniqueCFT.Report.Spatial (Cube)
open UniqueCFT.Entropy.Transfer (boundedSample boundedSample_ae)
open UniqueCFT.Entropy.Kosaki (dist_sq_of_sample)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a b : ℕ → ℝ} {μ : FieldLaw}
    {S T : ℕ → Finset Site} {F G : ℕ → SpinConfiguration → ℝ}
    {x : Lp ℝ 2 μ.toMeasure} {u v : ℕ → Lp ℝ 2 (law μ)}

abbrev cubeMap (hμ : IsSubsequentialScalingLimit ν p b μ) (g : Cube) :=
  Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ (g⁻¹).rigid.sample
    ((g⁻¹).rigid.preserving hμ)

private theorem cube_field (ν : CriticalState) (p : NormalizationTest)
    (g : Cube) {t : ℝ} (ht : 0 < t) (σ : SpinConfiguration) :
    normalizedMagnetization ν p t (σ ∘ g.site) =
      (g⁻¹).rigid.sample (normalizedMagnetization ν p t σ) :=
  Cube.action.field ν p g ht σ

theorem cube_limit (r : Realization ν p a μ) (hμ : IsSubsequentialScalingLimit ν p b μ)
    (g : Cube) (hF : ∀ j, SpinLocal (S j) (F j)) (hG : ∀ j, SpinLocal (T j) (G j))
    (he : ∀ j σ, G j σ = F j (σ ∘ g.site))
    (hu : ∀ j, u j =ᵐ[law μ] fun ω => F j (r.spin j ω))
    (hv : ∀ j, v j =ᵐ[law μ] fun ω => G j (r.spin j ω))
    (h : Tendsto u atTop (𝓝 (bulkMap μ x))) :
    Tendsto v atTop (𝓝 (bulkMap μ (cubeMap hμ g x))) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨m,f,H,C,hf,hH,hC,y,hy,hd⟩ :=
    exists_cylinder_univ x (show 0 < ε / 4 by linarith)
  let q := boundedCylinder f hH hC
  let q' := q.compContinuous ⟨(g⁻¹).rigid.sample, Cube.action.continuous (g⁻¹)⟩
  have hy' : cubeMap hμ g y =ᵐ[μ.toMeasure] ⇑q' :=
    (Lp.coeFn_compMeasurePreserving y ((g⁻¹).rigid.preserving hμ)).trans
      (((g⁻¹).rigid.preserving hμ).quasiMeasurePreserving.ae_eq_comp hy)
  have ht := r.sample_limit q hy
  have ht' := r.sample_limit q' hy'
  have hd' : dist (bulkMap μ x) (bulkMap μ y) < ε / 2 := by
    rw [LinearIsometry.dist_map]
    linarith
  filter_upwards [(h.dist ht).eventually_lt_const hd',
    Metric.tendsto_nhds.mp ht' _ (show 0 < ε / 4 by linarith)] with j hj hj'
  let M := normalizedMagnetization ν p (a j)
  obtain ⟨W,_,hw⟩ := cylinder_support ν p (r.limit.1.1 j) f
    (fun i => ⟨hf i, Set.subset_univ _⟩) H
  have hw' : SpinLocal W (fun σ => q (M σ)) := hw
  have hs : SpinLocal (S j ∪ W) (fun σ => (F j σ - q (M σ)) ^ 2) := by
    intro σ τ hστ
    have hz := ((hF j).mono Finset.subset_union_left) σ τ hστ
    have hz' : q (M σ) = q (M τ) := (hw'.mono Finset.subset_union_right) σ τ hστ
    simp only [hz,hz']
  have hm : Measurable M := normalized_measurable ν p (r.limit.1.1 j)
  have hdv : dist (v j) (boundedSample (law μ) (r.measurable_field j) q') =
      dist (u j) (boundedSample (law μ) (r.measurable_field j) q) := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [dist_sq_of_sample (r.measure j) (Reads.measurable (hG j))
      (q'.continuous.measurable.comp hm) (hv j) (boundedSample_ae (r.measurable_field j) q'),
      dist_sq_of_sample (r.measure j) (Reads.measurable (hF j))
      (q.continuous.measurable.comp hm) (hu j) (boundedSample_ae (r.measurable_field j) q)]
    refine Eq.trans ?_ (g.spin ν hs)
    apply integral_congr_ae
    exact Eventually.of_forall fun σ => by
      change (G j σ - q ((g⁻¹).rigid.sample (M σ))) ^ 2 =
        (F j (σ ∘ g.site) - q (M (σ ∘ g.site))) ^ 2
      unfold M
      rw [he, cube_field ν p g (r.limit.1.1 j)]
  refine (dist_triangle _ (boundedSample (law μ) (r.measurable_field j) q') _).trans_lt ?_
  refine (add_le_add le_rfl (dist_triangle _ (bulkMap μ (cubeMap hμ g y)) _)).trans_lt ?_
  rw [hdv, LinearIsometry.dist_map (bulkMap μ), LinearIsometry.dist_map, dist_comm y x]
  linarith

end StressTensor.KernelScale
end
