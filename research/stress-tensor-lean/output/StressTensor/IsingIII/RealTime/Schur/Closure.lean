module

public import StressTensor.IsingIII.RealTime.Schur.Adjoint
public import UniqueCFT.Entropy.Planar.CompressionPair

/-! Closed stress graph on the Hilbert space and its doubled realization.
The concrete row operators recover the action on the closure domain.
Invariance of the graph can be tested on strongly approximating bounded
operators which preserve the smooth domain and commute there. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Schur

open UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain Filter
open scoped InnerProductSpace Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} {A B : ℕ → ℕ → E →L[ℂ] E}
    {K L : ℕ → ℝ} {x y : E}

open UniqueCFT.Entropy.PulseWord.Algebra

namespace Controlled

variable (hA : Controlled U A K) (hU : PositiveSpectrum U)

theorem closable : (hA.op hU).IsClosable :=
  LinearPMap.isClosable_iff_exists_closed_extension.mpr
    ⟨_, LinearPMap.adjoint_isClosed (hA.adjoint.op_dense hU),
      (hA.adjoint_pair hU).le_adjoint (hA.adjoint.op_dense hU)⟩

theorem closed : (hA.op hU).closure.IsClosed := (hA.closable hU).closure_isClosed

theorem core : (hA.op hU).closure.HasCore (smoothDomain U) :=
  (hA.op hU).closureHasCore

theorem closure_dense : Dense ((hA.op hU).closure.domain : Set E) :=
  (hA.op_dense hU).mono (hA.op hU).le_closure.1

theorem closure_row {z : E × E} (hz : z ∈ (hA.op hU).closure.graph) (i : ℕ) :
    Band.proj U i z.2 = rowOp A i z.1 := by
  rw [← (hA.closable hU).graph_closure_eq_closure_graph] at hz
  have hc : IsClosed {p : E × E | Band.proj U i p.2 = rowOp A i p.1} :=
    isClosed_eq ((Band.proj U i).continuous.comp continuous_snd)
      ((rowOp A i).continuous.comp continuous_fst)
  refine hc.closure_subset_iff.mpr ?_ hz
  intro p hp
  obtain ⟨x, rfl⟩ := ((hA.op hU).mem_graph_iff').mp hp
  exact hA.project_row hU x.property i

/-- On the closure domain the very same series converges to the
operator value, even if the input is no longer smooth. -/
theorem closure_sum {z : E × E} (hz : z ∈ (hA.op hU).closure.graph) :
    HasSum (fun i => ∑' l, A i l z.1) z.2 := by
  refine (Band.hasSum_proj hU z.2).congr_fun fun i => ?_
  rw [hA.closure_row hU hz]
  exact (hA.row_apply i z.1).tsum_eq

theorem closure_apply (x : (hA.op hU).closure.domain) :
    (hA.op hU).closure x = reconstruct A x.val :=
  (hA.closure_sum hU ((hA.op hU).closure.mem_graph x)).tsum_eq.symm

theorem closure_graph_iff :
    (x, y) ∈ (hA.op hU).closure.graph ↔
      x ∈ (hA.op hU).closure.domain ∧ reconstruct A x = y := by
  refine ⟨fun hz =>
    ⟨LinearPMap.mem_domain_of_mem_graph hz, (hA.closure_sum hU hz).tsum_eq⟩, ?_⟩
  rintro ⟨hx, rfl⟩
  have h := (hA.op hU).closure.mem_graph ⟨x, hx⟩
  rwa [hA.closure_apply] at h

/-- The adjoint identity extends in both graph variables. -/
theorem closure_pairing (hB : Controlled U B L)
    (h : ∀ i l x y, ⟪x, A i l y⟫_ℂ = ⟪B l i x, y⟫_ℂ)
    {p q : E × E} (hp : p ∈ (hA.op hU).closure.graph) (hq : q ∈ (hB.op hU).closure.graph) :
    ⟪q.1, p.2⟫_ℂ = ⟪q.2, p.1⟫_ℂ := by
  rw [← (hA.closable hU).graph_closure_eq_closure_graph] at hp
  rw [← (hB.closable hU).graph_closure_eq_closure_graph] at hq
  have hc : IsClosed {z : E × E | ⟪z.1, p.2⟫_ℂ = ⟪z.2, p.1⟫_ℂ} :=
    isClosed_eq (continuous_fst.inner continuous_const) (continuous_snd.inner continuous_const)
  refine hc.closure_subset_iff.mpr ?_ hq
  intro z hz
  obtain ⟨x, rfl⟩ := ((hB.op hU).mem_graph_iff').mp hz
  have hd : IsClosed {w : E × E | ⟪x.val, w.2⟫_ℂ = ⟪hB.op hU x, w.1⟫_ℂ} :=
    isClosed_eq (continuous_const.inner continuous_snd) (continuous_const.inner continuous_fst)
  refine hd.closure_subset_iff.mpr ?_ hp
  intro w hw
  obtain ⟨y, rfl⟩ := ((hA.op hU).mem_graph_iff').mp hw
  exact hA.pairing hU hB h x.property y.property

theorem closure_symmetric (h : ∀ i l x y, ⟪x, A i l y⟫_ℂ = ⟪A l i x, y⟫_ℂ) :
    (hA.op hU).closure.IsFormalAdjoint (hA.op hU).closure :=
  fun x y => (hA.closure_pairing hU hA h
    ((hA.op hU).closure.mem_graph y) ((hA.op hU).closure.mem_graph x)).symm

/-- Hilbert direct sum convention used by the magnetic local algebra. -/
def closedGraph : Submodule ℂ (Double.Space E) :=
  (hA.op hU).closure.graph.comap (WithLp.prodContinuousLinearEquiv 2 ℂ E E).toLinearEquiv.toLinearMap

theorem closedGraph_closed : IsClosed (hA.closedGraph hU : Set (Double.Space E)) :=
  (show IsClosed ((hA.op hU).closure.graph : Set (E × E)) from hA.closed hU).preimage
    (WithLp.prodContinuousLinearEquiv 2 ℂ E E).continuous

theorem pair_mem_iff : Double.pair x y ∈ hA.closedGraph hU ↔
    x ∈ (hA.op hU).closure.domain ∧ reconstruct A x = y :=
  hA.closure_graph_iff hU

theorem smooth_pair (hx : SmoothVector U x) :
    Double.pair x (reconstruct A x) ∈ hA.closedGraph hU :=
  (hA.pair_mem_iff hU).mpr ⟨(hA.op hU).le_closure.1 hx, rfl⟩

variable {X : E →L[ℂ] E}

/-- To prove closed graph invariance it suffices to test the smooth core,
allowing the image to lie only in the closure domain. -/
theorem preserve_of_core
    (h : ∀ x, SmoothVector U x →
      Double.pair (X x) (X (reconstruct A x)) ∈ hA.closedGraph hU) :
    ∀ z ∈ hA.closedGraph hU, Double.diag X z ∈ hA.closedGraph hU := by
  have hc : IsClosed ((hA.op hU).closure.graph : Set (E × E)) := hA.closed hU
  have hp := hc.preimage (X.prodMap X).continuous
  intro z hz
  change z.ofLp ∈ (hA.op hU).closure.graph at hz
  rw [← (hA.closable hU).graph_closure_eq_closure_graph] at hz
  change (X.prodMap X) z.ofLp ∈ (hA.op hU).closure.graph
  refine hp.closure_subset_iff.mpr ?_ hz
  intro p hp'
  obtain ⟨x, rfl⟩ := ((hA.op hU).mem_graph_iff').mp hp'
  exact h x.val x.property

theorem preserve_of_commutes
    (h : ∀ x, SmoothVector U x → SmoothVector U (X x) ∧
      reconstruct A (X x) = X (reconstruct A x)) :
    ∀ z ∈ hA.closedGraph hU, Double.diag X z ∈ hA.closedGraph hU := by
  apply hA.preserve_of_core hU
  intro x hx
  rw [← (h x hx).2]
  exact hA.smooth_pair hU (h x hx).1

/-- A strong limit of the commuting regularizations need not preserve
the smooth domain. Only convergence on the two smooth vectors is used. -/
theorem preserve_of_limit {ι : Type*} {f : Filter ι} [f.NeBot] {V : ι → E →L[ℂ] E}
    (hl : ∀ x, SmoothVector U x → Tendsto (fun j => V j x) f (𝓝 (X x)))
    (h : ∀ x, SmoothVector U x → ∀ᶠ j in f, SmoothVector U (V j x) ∧
      reconstruct A (V j x) = V j (reconstruct A x)) :
    ∀ z ∈ hA.closedGraph hU, Double.diag X z ∈ hA.closedGraph hU := by
  apply hA.preserve_of_core hU
  intro x hx
  have hc : IsClosed ((hA.op hU).closure.graph : Set (E × E)) := hA.closed hU
  refine hc.mem_of_tendsto ((hl x hx).prodMk_nhds (hl _ (hA.smooth hU hx))) ?_
  filter_upwards [h x hx] with j hj
  change (V j x, V j (reconstruct A x)) ∈ (hA.op hU).closure.graph
  rw [← hj.2]
  exact hA.smooth_pair hU hj.1

theorem closure_commutes
    (h : ∀ z ∈ hA.closedGraph hU, Double.diag X z ∈ hA.closedGraph hU)
    (hx : x ∈ (hA.op hU).closure.domain) :
    X x ∈ (hA.op hU).closure.domain ∧ reconstruct A (X x) = X (reconstruct A x) :=
  (hA.pair_mem_iff hU).mp (h _ ((hA.pair_mem_iff hU).mpr ⟨hx, rfl⟩))

end Controlled
end StressTensor.IsingIII.RealTime.Schur
end
