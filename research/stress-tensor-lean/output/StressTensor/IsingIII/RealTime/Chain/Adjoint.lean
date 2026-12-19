module

public import StressTensor.IsingIII.RealTime.Chain.Graph
public import StressTensor.IsingIII.RealTime.Unit.Local

/-! The polynomial vectors are a core for each smeared point matrix.
For a compact real magnetic test the original word criterion for the
adjoint transfers through the change of units. The adjoint of the
smooth-domain operator is exactly its closure. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Chain

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Radial (Ambient localSpace localSpace_mono)
open scoped InnerProductSpace ComplexConjugate

attribute [local instance] Wick.plane_le

open UniqueCFT.Entropy.PulseWord.Algebra
open StressTensor.IsingIII.RealTime.Oscillation (complexify)
open scoped Topology SchwartzMap

variable {R : WightmanFamily 2}

theorem operator_core (P : PointMatrix R) (f : 𝓢(Point 2, ℂ)) :
    (P.operator f).closure.HasCore (GNS.domain R) := by
  let T := (P.operator f).closure
  let U := T.domRestrict (GNS.domain R)
  have ht : T.IsClosed := P.closed f
  have hu : U ≤ T := LinearPMap.domRestrict_le
  have hc := ht.isClosable.leIsClosable hu
  have hd : GNS.domain R ≤ T.domain := (polynomial_smooth R).trans (P.operator f).le_closure.1
  refine ⟨hd, le_antisymm (LinearPMap.le_of_le_graph ?_) (LinearPMap.le_of_le_graph ?_)⟩
  · change U.closure.graph ≤ T.graph
    rw [← hc.graph_closure_eq_closure_graph]
    exact (show IsClosed (T.graph : Set (GNS.space R × GNS.space R)) from ht).closure_subset_iff.mpr
      (LinearPMap.le_graph_of_le hu)
  · let A := (WithLp.prodContinuousLinearEquiv 2 ℂ (GNS.space R) (GNS.space R))
    let S := U.closure.graph.comap A.toLinearEquiv.toLinearMap
    have hs : IsClosed (S : Set (Double.Space (GNS.space R))) :=
      (show IsClosed (U.closure.graph : Set (GNS.space R × GNS.space R)) from hc.closure_isClosed).preimage A.continuous
    have he : (P.controlled f).closedGraph (spectrum R) ≤ S := by
      apply (graph_le_iff P f hs).mpr
      intro v
      have hv := GNS.vector_mem R v
      let x : T.domain := ⟨_, hd hv⟩
      let y : U.domain := ⟨_, hv, hd hv⟩
      have hy : U y = P.field f (GNS.vector R v) :=
        (show U y = T x from rfl).trans
          ((P.controlled f).closure_apply (spectrum R) x)
      change (GNS.vector R v, P.field f (GNS.vector R v)) ∈ U.closure.graph
      rw [← hy]
      exact LinearPMap.le_graph_of_le U.le_closure (U.mem_graph y)
    intro p hp
    exact he (show WithLp.toLp 2 p ∈ (P.controlled f).closedGraph (spectrum R) from hp)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z μ R Δ) {p : NormalizationTest} (ha : IsVanishingMesh a)
    (M : Unit.Model μ R p)

include h in
/-- Transfer the compact magnetic adjoint criterion to the original
units. A word of length n+1 contributes the additional field factor. -/
theorem magnetic_essential : Edge.EssentialFields R := by
  obtain ⟨q⟩ := (inferInstance : Nonempty NormalizationTest)
  obtain ⟨b, _, hb, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let N := Unit.model h q
  have he := Wick.essentialFields (tangent h q (a := b) ⟨hb, ht⟩) N.reconstruction
  intro f hf x y hxy
  rw [N.graph_iff]
  apply he f hf
  intro u
  rw [← N.J.symm.inner_map_map (GNS.vector N.S (f :: u)),
    ← N.J.symm.inner_map_map (GNS.vector N.S u), N.word_symm, N.word_symm,
    map_smul, LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply,
    inner_smul_left, inner_smul_left, inner_smul_right, hxy]
  simp only [List.length_cons, pow_succ, map_mul, map_pow, map_inv₀, Complex.conj_ofReal, mul_assoc]

private theorem magnetic_adjoint_le {f : RealTest} (hf : HasCompactSupport (f : Point 2 → ℝ))
    {T : GNS.space R →ₗ.[ℂ] GNS.space R} (hd : Dense (T.domain : Set (GNS.space R)))
    (ht : (magneticMatrix h ha M).operator (complexify f) ≤ T) :
    T.adjoint ≤ ((magneticMatrix h ha M).operator (complexify f)).closure := by
  apply LinearPMap.le_of_le_graph
  intro z hz
  obtain ⟨x, rfl⟩ := (T.adjoint.mem_graph_iff').mp hz
  change Double.pair x.val (T.adjoint x) ∈
    ((magneticMatrix h ha M).controlled (complexify f)).closedGraph (spectrum R)
  rw [magnetic_graph]
  apply magnetic_essential h f hf
  intro u
  let y : ((magneticMatrix h ha M).operator (complexify f)).domain :=
    ⟨_, GNS.vector_smooth R Diamond.time u⟩
  let w : T.domain := ⟨y.val, ht.1 y.property⟩
  rw [← magnetic_word h ha M f u]
  have he : magneticField h ha M (complexify f) (GNS.vector R u) = T w := ht.2 (x := y) rfl
  rw [he]
  exact (LinearPMap.adjoint_isFormalAdjoint hd).symm w x

/-- Essential self-adjointness on the full smooth domain, for the
actual magnetic field in the original Hilbert space. -/
theorem magnetic_operator_adjoint {f : RealTest} (hf : HasCompactSupport (f : Point 2 → ℝ)) :
    ((magneticMatrix h ha M).operator (complexify f)).adjoint =
      ((magneticMatrix h ha M).operator (complexify f)).closure := by
  let T := (magneticMatrix h ha M).operator (complexify f)
  have hd : Dense (T.domain : Set (GNS.space R)) :=
    ((magneticMatrix h ha M).controlled _).op_dense (spectrum R)
  refine le_antisymm (magnetic_adjoint_le h ha M hf hd le_rfl) (LinearPMap.le_of_le_graph ?_)
  rw [← ((magneticMatrix h ha M).closable _).graph_closure_eq_closure_graph]
  have hc : IsClosed (T.adjoint.graph : Set (GNS.space R × GNS.space R)) := LinearPMap.adjoint_isClosed hd
  exact hc.closure_subset_iff.mpr (LinearPMap.le_graph_of_le
    (((magneticMatrix_hermitian h ha M).symmetric f).le_adjoint hd))

theorem magnetic_selfAdjoint {f : RealTest} (hf : HasCompactSupport (f : Point 2 → ℝ)) :
    IsSelfAdjoint ((magneticMatrix h ha M).operator (complexify f)).closure := by
  rw [LinearPMap.isSelfAdjoint_def]
  have hd := ((magneticMatrix h ha M).controlled (complexify f)).closure_dense (spectrum R)
  exact le_antisymm (magnetic_adjoint_le h ha M hf hd (LinearPMap.le_closure _))
    (((magneticMatrix_hermitian h ha M).closure f).le_adjoint hd)

end StressTensor.IsingIII.RealTime.Chain
end
