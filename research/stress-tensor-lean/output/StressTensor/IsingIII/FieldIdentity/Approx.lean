module

public import StressTensor.IsingIII.FieldIdentity.Graph
public import StressTensor.IsingIII.RealTime.Band.Core

/-! # From energy approximation to graphs of unbounded operators -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.FieldIdentity

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped InnerProductSpace Topology ComplexConjugate

open UniqueCFT.Diamond.Domain
open StressTensor.IsingIII.RealTime

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} {A B : E →ₗ.[ℂ] E} {P : Submodule ℂ E}

/-- Sequential graph approximation on the original domain.
No closability of the original operator is needed for this predicate. -/
def Approx (A : E →ₗ.[ℂ] E) (P : Submodule ℂ E) : Prop :=
  ∀ x : A.domain, ∃ u : ℕ → A.domain, (∀ n, (u n : E) ∈ P) ∧
    Tendsto (fun n => (u n : E)) atTop (𝓝 (x : E)) ∧
    Tendsto (fun n => A (u n)) atTop (𝓝 (A x))

/-- A finite loss of shifted-energy powers on a smooth domain suffices
for approximation in the graph of the field. -/
theorem approx_of_graphCore (hd : ∀ x, x ∈ A.domain ↔ SmoothVector U x)
    (hP : Band.GraphCore U (P : Set E)) {C : ℝ} {k : ℕ}
    (hb : ∀ x : A.domain, ‖A x‖ ≤ C * ‖(Band.shift U)^[k] x.val‖) :
    Approx A P := by
  intro x
  have hx := (hd _).mp x.property
  obtain ⟨w, hw, ht⟩ := hP x.val hx
  let u : ℕ → A.domain := fun n => ⟨w n, (hd _).mpr (hw n).2⟩
  refine ⟨u, fun n => (hw n).1, ht 0, ?_⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have he := (tendsto_iff_norm_sub_tendsto_zero.mp (ht k)).const_mul C
  rw [mul_zero] at he
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) he
  have hh := hb (u n - x)
  rw [A.map_sub, Submodule.coe_sub, Band.power_sub (hw n).2 hx] at hh
  exact hh

omit [CompleteSpace E] in
theorem Approx.scale (h : Approx A P) (c : ℂ) : Approx (c • A) P := by
  intro x
  obtain ⟨u, hu, hv, ht⟩ := h x
  exact ⟨u, hu, hv, ht.const_smul c⟩

omit [CompleteSpace E] in
theorem Approx.graph_le (ha : Approx A P) (hb : B.IsClosable)
    (he : ∀ x : A.domain, (x : E) ∈ P → ((x : E), A x) ∈ B.closure.graph) :
    A.graph ≤ B.closure.graph := by
  intro z hz
  obtain ⟨x, rfl⟩ := A.mem_graph_iff'.mp hz
  obtain ⟨u, hu, ht, hv⟩ := ha x
  exact (show IsClosed (B.closure.graph : Set (E × E)) from hb.closure_isClosed).mem_of_tendsto
    (ht.prodMk_nhds hv) (Eventually.of_forall fun n => he (u n) (hu n))

omit [CompleteSpace E] in
theorem Approx.closure_le (ha : Approx A P) (hb : B.IsClosable)
    (he : ∀ x : A.domain, (x : E) ∈ P → ((x : E), A x) ∈ B.closure.graph) :
    A.closure ≤ B.closure := by
  have hl := ha.graph_le hb he
  have hc := hb.closureIsClosable.leIsClosable (LinearPMap.le_of_le_graph hl)
  apply LinearPMap.le_of_le_graph
  rw [← hc.graph_closure_eq_closure_graph]
  exact (show IsClosed (B.closure.graph : Set (E × E)) from hb.closure_isClosed).closure_subset_iff.mpr hl

omit [CompleteSpace E] in
theorem Approx.core (ha : Approx A P) (hA : A.IsClosable) (hp : P ≤ A.domain) :
    A.closure.HasCore P := by
  let V := (A.domRestrict P).graph
  have he : Submodule.span ℂ (Prod.fst '' (V : Set (E × E))) = P := by
    change Submodule.span ℂ (LinearMap.fst ℂ E E '' (V : Set (E × E))) = P
    rw [← Submodule.map_span, Submodule.span_eq]
    exact (A.domRestrict P).graph_map_fst_eq_domain.trans (inf_eq_left.mpr hp)
  exact (graph_and_core (P := P) hA
    (V := (V : Set (E × E))) (LinearPMap.le_graph_of_le LinearPMap.domRestrict_le) he ha).2

end StressTensor.IsingIII.FieldIdentity
