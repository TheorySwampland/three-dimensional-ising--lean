module

public import StressTensor.IsingIII.FieldIdentity.Orbit
public import QFTInfra.WightmanAxiom.Affiliation

/-! # Affiliated formal adjoints on the original domains -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.FieldIdentity

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped InnerProductSpace Topology ComplexConjugate

open QFTInfra.WightmanAxiom (IsAffiliated)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A B A' B' : E →ₗ.[ℂ] E} {x y u v Ω : E} {c : ℂ}

theorem formal_closure_left (h : A.IsFormalAdjoint B) (hc : A.IsClosable) :
    A.closure.IsFormalAdjoint B := by
  intro p q
  have hp := A.closure.mem_graph p
  rw [← hc.graph_closure_eq_closure_graph] at hp
  have he : IsClosed {z : E × E | ⟪z.2, q.val⟫_ℂ = ⟪z.1, B q⟫_ℂ} :=
    isClosed_eq (continuous_snd.inner continuous_const) (continuous_fst.inner continuous_const)
  apply he.closure_subset_iff.mpr _ hp
  rintro ⟨r,s⟩ hrs
  exact graph_pairing h hrs (B.mem_graph q)

theorem formal_scale (h : A.IsFormalAdjoint B) (c : ℂ) :
    (conj c • A).IsFormalAdjoint (c • B) := by
  intro x y
  change ⟪conj c • A x, y.val⟫_ℂ = ⟪x.val, c • B y⟫_ℂ
  rw [inner_smul_left, inner_smul_right, starRingEnd_self_apply, h x y]

variable [CompleteSpace E] {M : VonNeumannAlgebra E}

theorem closable_of_formal (h : A.IsFormalAdjoint B) (hd : Dense (A.domain : Set E)) :
    B.IsClosable :=
  LinearPMap.isClosable_iff_exists_closed_extension.mpr
    ⟨_, LinearPMap.adjoint_isClosed hd, h.le_adjoint hd⟩

/-- The smears of the conjugate tests need only be formal adjoints on
the original domains. Their affiliated closures transport the vacuum
identity to the whole commutant orbit. -/
theorem affiliated_formal_intersection
    (ha : A'.IsFormalAdjoint A) (hb : B'.IsFormalAdjoint B)
    (la : IsAffiliated A' M) (lb : IsAffiliated B' M)
    (hd : Dense {z : E | ∃ Y : E →L[ℂ] E, Y ∈ M.commutant ∧ z = Y Ω})
    (hΩ : (Ω, c • v) ∈ A'.graph) (hΩ' : (Ω,v) ∈ B'.graph)
    (hx : (x,y) ∈ A.graph) (hu : (x,u) ∈ B.graph) :
    y = conj c • u := by
  apply conjugate_on_intersection (formal_closure_left ha la.1)
    (formal_closure_left hb lb.1) hd _ hx hu
  rintro _ ⟨Y, hY, rfl⟩
  refine ⟨Y v, ?_, lb.2 Y hY (Ω,v) (LinearPMap.le_graph_of_le B'.le_closure hΩ')⟩
  rw [← map_smul]
  exact la.2 Y hY (Ω,c • v) (LinearPMap.le_graph_of_le A'.le_closure hΩ)

end StressTensor.IsingIII.FieldIdentity
