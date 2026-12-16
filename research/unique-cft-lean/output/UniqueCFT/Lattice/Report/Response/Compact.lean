module

public import UniqueCFT.Lattice.Report.Response.Calibration
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! A single limiting functional for all finite spin readings. The
extension beyond local functions is algebraic and carries no estimates
or convergence assertions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Response

open Filter Mixing QFTModel.Ising3D
open scoped Topology

/-- Functions of finitely many spins form a real vector space. -/
def localSpace : Submodule ℝ (SpinConfiguration → ℝ) where
  carrier := {F | ∃ S : Finset Site, SpinLocal S F}
  zero_mem' := ⟨∅,fun _ _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨S,hf⟩ ⟨T,hg⟩
    refine ⟨S ∪ T, fun σ τ h => ?_⟩
    exact congrArg₂ (· + ·) (hf.mono Finset.subset_union_left σ τ h)
      (hg.mono Finset.subset_union_right σ τ h)
  smul_mem' := by
    rintro c f ⟨S,hf⟩
    exact ⟨S,fun σ τ h => congrArg (c • ·) (hf σ τ h)⟩

variable {ι : Type*} {l : Filter ι}

theorem functional_of_limits [l.NeBot] (T : ι → localSpace →ₗ[ℝ] ℝ)
    (h : ∀ F : localSpace, ∃ c, Tendsto (fun i => T i F) l (𝓝 c)) :
    ∃ L : Functional, ∀ F : localSpace, Tendsto (fun i => T i F) l (𝓝 (L F.val)) := by
  choose g hg using h
  let G : localSpace →ₗ[ℝ] ℝ := {
    toFun := g
    map_add' := fun x y => tendsto_nhds_unique (hg (x+y))
      (((hg x).add (hg y)).congr fun i => (T i).map_add x y |>.symm)
    map_smul' := fun c x => tendsto_nhds_unique (hg (c • x))
      (((hg x).const_smul c).congr fun i => (T i).map_smul c x |>.symm) }
  obtain ⟨L,he⟩ := G.exists_extend
  refine ⟨L, fun F => ?_⟩
  change Tendsto _ _ (𝓝 ((L.comp localSpace.subtype) F))
  rw [he]
  exact hg F

/-- At an ultrafilter the boundedness of each individual local reading
suffices for simultaneous linear extension. -/
theorem functional_of_bounded (u : Ultrafilter ι) (T : ι → localSpace →ₗ[ℝ] ℝ)
    (h : ∀ F : localSpace, ∃ C, ∀ᶠ i in (u : Filter ι), |T i F| ≤ C) :
    ∃ L : Functional, ∀ F : localSpace, Tendsto (fun i => T i F) u (𝓝 (L F.val)) := by
  apply functional_of_limits T
  intro F
  obtain ⟨C,hC⟩ := h F
  have hb : (u.map (fun i => T i F) : Filter ℝ) ≤ 𝓟 (Set.Icc (-C) C) := by
    rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]
    exact hC.mono fun i hi => abs_le.mp hi
  obtain ⟨z,_,hz⟩ := isCompact_Icc.ultrafilter_le_nhds _ hb
  rw [Ultrafilter.coe_map] at hz
  exact ⟨z,hz⟩

end UniqueCFT.Report.Response
end
