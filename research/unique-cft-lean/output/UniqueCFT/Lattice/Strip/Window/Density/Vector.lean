module

public import UniqueCFT.Lattice.Strip.Window.Density.Scalar
public import UniqueCFT.Lattice.Strip.Window.Single.Coupling

/-! Convert convergence of bounded scalar readings on the common
coupling into convergence in the true single-copy plane L². -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki QFTModel.Ising3D Likelihood Coupling

namespace Density

set_option synthInstance.maxSize 512

variable {μ : FieldLaw} {F G : ℕ → Coupling.Space → ℝ}

open UniqueCFT.Transfer (bulkMap germSpace)

namespace Scalar

variable (f : Scalar μ F)

theorem mem : MemLp f.value 2 μ.toMeasure := by
  obtain ⟨K, h⟩ := f.bounded
  exact MemLp.of_bound (f.visible.mono (localGerm_le Set.univ) le_rfl).aestronglyMeasurable
    K (h.mono fun _ h' => by rwa [Real.norm_eq_abs])

def vector : Lp ℝ 2 μ.toMeasure := f.mem.toLp _

theorem vector_ae : f.vector =ᵐ[μ.toMeasure] f.value := f.mem.coeFn_toLp

theorem vector_mem : f.vector ∈ germSpace μ Set.univ :=
  mem_lpMeas_iff_aestronglyMeasurable.mpr (f.visible.aestronglyMeasurable.congr f.vector_ae.symm)

theorem vector_read : bulkMap μ f.vector =ᵐ[law μ] f.value ∘ Prod.fst :=
  (Lp.coeFn_compMeasurePreserving f.vector (limit_law μ)).trans
    ((limit_law μ).quasiMeasurePreserving.ae_eq_comp f.vector_ae)

theorem strong {x : ℕ → Lp ℝ 2 (law μ)} (hx : ∀ n, x n =ᵐ[law μ] F n) :
    Tendsto x atTop (𝓝 (bulkMap μ f.vector)) := by
  obtain ⟨K, hK, hb⟩ := f.bound
  let v := Single.embed μ (Single.one μ)
  have he : v =ᵐ[law μ] fun _ => (1 : ℝ) := Single.one_ae μ
  refine l2_mul_of_measure (m := F) hK (fun n => (f.meas n).aestronglyMeasurable)
    (hb.mono fun _ h => .of_forall h) (tendsto_const_nhds (x := v)) ?_ f.limit ?_
  · intro n
    filter_upwards [he, hx n] with ω h h'
    rw [h, h', mul_one]
  · filter_upwards [he, f.vector_read] with ω h h'
    rw [h, h', mul_one]

def const (μ : FieldLaw) (c : ℝ) : Scalar μ (fun _ _ => c) where
  value _ := c
  meas _ := measurable_const
  visible := measurable_const
  bound := ⟨_, abs_nonneg c, .of_forall fun _ _ => le_rfl⟩
  bounded := ⟨_, .of_forall fun _ => le_rfl⟩
  limit := tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
    (.of_forall fun _ => tendsto_const_nhds)

end Scalar

end Density


end UniqueCFT.StripWindow
end
