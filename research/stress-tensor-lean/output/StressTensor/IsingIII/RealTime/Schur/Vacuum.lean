module

public import StressTensor.IsingIII.RealTime.Schur.Approximation
public import StressTensor.IsingIII.RealTime.Schur.Closure

/-! From affiliation of a symmetric operator to bounded self-adjoint
approximants. The approximating sequence depends only on the graph,
so the same operators belong to every algebra under consideration. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Schur

open UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain Filter
open scoped InnerProductSpace Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} {A B : ℕ → ℕ → E →L[ℂ] E}
    {K L : ℕ → ℝ} {x y : E}

open UniqueCFT.Entropy.PulseWord.Algebra

namespace SymmetricGraph

variable {M : VonNeumannAlgebra E} {T : E →ₗ.[ℂ] E}

def graph (T : E →ₗ.[ℂ] E) : Submodule ℂ (Double.Space E) :=
  T.graph.comap (WithLp.prodContinuousLinearEquiv 2 ℂ E E).toLinearEquiv.toLinearMap

omit [CompleteSpace E] in
theorem of_operator (hc : T.IsClosed) (hd : Dense (T.domain : Set E))
    (hs : T.IsFormalAdjoint T) : SymmetricGraph (graph T) where
  closed := (show IsClosed (T.graph : Set (E × E)) from hc).preimage
    (WithLp.prodContinuousLinearEquiv 2 ℂ E E).continuous
  dense := hd.mono (fun x hx => ⟨T ⟨x, hx⟩, T.mem_graph ⟨x, hx⟩⟩)
  symmetric := by
    intro x y z w hxy hzw
    change (x, y) ∈ T.graph at hxy
    change (z, w) ∈ T.graph at hzw
    obtain ⟨u, hu, hu'⟩ := T.mem_graph_iff.mp hxy
    obtain ⟨v, hv, hv'⟩ := T.mem_graph_iff.mp hzw
    change u.val = x at hu
    change v.val = z at hv
    change T u = y at hu'
    change T v = w at hv'
    rw [← hu, ← hu', ← hv, ← hv']
    exact (hs u v).symm

/-- One sequence converges on the full domain, without a cyclicity
hypothesis on the vector or a self-adjointness hypothesis on the field. -/
theorem operator_approx (hc : T.IsClosed) (hd : Dense (T.domain : Set E))
    (hs : T.IsFormalAdjoint T) (ha : Affiliated (graph T) M) :
    ∃ F : ℕ → E →L[ℂ] E, (∀ n, F n ∈ M ∧ IsSelfAdjoint (F n)) ∧
      ∀ x : T.domain, Tendsto (fun n => F n x.val) atTop (𝓝 (T x)) := by
  have h := of_operator hc hd hs
  exact ⟨h.approx, fun n => ⟨h.approx_mem ha n, h.approx_selfAdjoint n⟩,
    fun x => h.approx_limit (T.mem_graph x)⟩

end SymmetricGraph

namespace Controlled

variable (hA : Controlled U A K) (hU : PositiveSpectrum U)
    (hs : ∀ i l x y, ⟪x, A i l y⟫_ℂ = ⟪A l i x, y⟫_ℂ) {M : VonNeumannAlgebra E}

include hs

theorem symmetricGraph : SymmetricGraph (hA.closedGraph hU) :=
  SymmetricGraph.of_operator (hA.closed hU) (hA.closure_dense hU) (hA.closure_symmetric hU hs)

/-- Simultaneous membership is useful for intersections of wedge algebras. -/
theorem simultaneous :
    ∃ F : ℕ → E →L[ℂ] E, (∀ n, IsSelfAdjoint (F n)) ∧
      (∀ M : VonNeumannAlgebra E, SymmetricGraph.Affiliated (hA.closedGraph hU) M →
        ∀ n, F n ∈ M) ∧
      ∀ x ∈ (hA.op hU).closure.domain, Tendsto (fun n => F n x) atTop (𝓝 (reconstruct A x)) := by
  have h := hA.symmetricGraph hU hs
  exact ⟨h.approx, h.approx_selfAdjoint, fun _ ha => h.approx_mem ha,
    fun _ hx => h.approx_limit ((hA.pair_mem_iff hU).mpr ⟨hx, rfl⟩)⟩

theorem vacuum (ha : SymmetricGraph.Affiliated (hA.closedGraph hU) M)
    (hx : SmoothVector U x) : reconstruct A x ∈ UniqueCFT.Modular.localSpace M x :=
  (hA.symmetricGraph hU hs).localSpace ha (hA.smooth_pair hU hx)

theorem vacuum_approx (ha : SymmetricGraph.Affiliated (hA.closedGraph hU) M)
    (hx : SmoothVector U x) :
    ∃ F : ℕ → E →L[ℂ] E, (∀ n, F n ∈ M ∧ IsSelfAdjoint (F n)) ∧
      Tendsto (fun n => F n x) atTop (𝓝 (reconstruct A x)) := by
  have h := hA.symmetricGraph hU hs
  exact ⟨h.approx, fun n => ⟨h.approx_mem ha n, h.approx_selfAdjoint n⟩,
    h.approx_limit (hA.smooth_pair hU hx)⟩

end Controlled
end StressTensor.IsingIII.RealTime.Schur
end
