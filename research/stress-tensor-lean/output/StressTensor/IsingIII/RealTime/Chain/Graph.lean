module

public import StressTensor.IsingIII.RealTime.Chain.Core
public import StressTensor.IsingIII.RealTime.Word.Joint
public import StressTensor.IsingIII.RealTime.Schur.Approximation
public import UniqueCFT.Conformal.Spectrum.Net

/-! The polynomial words determine the entire closed graph of every
smeared point matrix. In the magnetic case the graph is exactly the one
used to define the original local algebra, even for noncompact tests. -/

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

variable {R : WightmanFamily 2} (P : PointMatrix R) (g : 𝓢(Point 2, ℂ))
    {S : Submodule ℂ (Double.Space (GNS.space R))}

theorem pair_mem_polynomial
    (hw : ∀ v : List RealTest, Double.pair (GNS.vector R v) (P.field g (GNS.vector R v)) ∈ S)
    {x : GNS.space R} (hx : x ∈ GNS.domain R) : Double.pair x (P.field g x) ∈ S := by
  rw [polynomial_span] at hx
  suffices Smooth R x ∧ Double.pair x (P.field g x) ∈ S from this.2
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    exact ⟨GNS.vector_smooth R Diamond.time v, hw v⟩
  | zero =>
    have hz : P.field g 0 = 0 := congrArg Subtype.val (map_zero (P.action g))
    rw [hz]
    exact ⟨(domain R).zero_mem, S.zero_mem⟩
  | add x y _ _ hx hy =>
    rw [P.field_add g hx.1 hy.1]
    exact ⟨(domain R).add_mem hx.1 hy.1, S.add_mem hx.2 hy.2⟩
  | smul c x _ hx =>
    rw [P.field_smul g c hx.1]
    exact ⟨(domain R).smul_mem c hx.1, S.smul_mem c hx.2⟩

theorem pair_mem_smooth (hc : IsClosed (S : Set (Double.Space (GNS.space R))))
    (hw : ∀ v : List RealTest, Double.pair (GNS.vector R v) (P.field g (GNS.vector R v)) ∈ S)
    {x : GNS.space R} (hx : Smooth R x) : Double.pair x (P.field g x) ∈ S := by
  obtain ⟨v, hv, ht⟩ := word_core R x hx
  have h₁ : Tendsto v atTop (𝓝 x) := ht 0
  have h₂ : Tendsto (fun i => P.field g (v i)) atTop (𝓝 (P.field g x)) :=
    P.tendsto_graph (u := fun _ => g) (v := v) tendsto_const_nhds hx
      (Eventually.of_forall fun i => (hv i).2) 0 (ht 3)
  exact (hc.preimage (WithLp.prod_continuous_toLp 2 (GNS.space R) (GNS.space R))).mem_of_tendsto
    (h₁.prodMk_nhds h₂) (Eventually.of_forall fun i => pair_mem_polynomial P g hw (hv i).1)

/-- Testing graph inclusion on arbitrary real magnetic words is sufficient
for any point matrix, including each component of the stress tensor. -/
theorem graph_le_iff (hc : IsClosed (S : Set (Double.Space (GNS.space R)))) :
    (P.controlled g).closedGraph (spectrum R) ≤ S ↔
      ∀ v : List RealTest, Double.pair (GNS.vector R v) (P.field g (GNS.vector R v)) ∈ S := by
  refine ⟨fun h v => h ((P.controlled g).smooth_pair (spectrum R)
    (GNS.vector_smooth R Diamond.time v)), ?_⟩
  intro hw z hz
  change z.ofLp ∈ (P.operator g).closure.graph at hz
  rw [← (P.closable g).graph_closure_eq_closure_graph] at hz
  have hp := hc.preimage (WithLp.prod_continuous_toLp 2 (GNS.space R) (GNS.space R))
  refine hp.closure_subset_iff.mpr ?_ hz
  intro y hy
  obtain ⟨x, rfl⟩ := ((P.operator g).mem_graph_iff').mp hy
  exact pair_mem_smooth P g hc hw x.property

/-- For a bounded operator the invariance of the entire closed graph
can be tested on ordinary magnetic words alone. -/
theorem graph_preserved_iff (B : GNS.space R →L[ℂ] GNS.space R) :
    (∀ z ∈ (P.controlled g).closedGraph (spectrum R),
        Double.diag B z ∈ (P.controlled g).closedGraph (spectrum R)) ↔
    ∀ v : List RealTest, Double.pair (B (GNS.vector R v)) (B (P.field g (GNS.vector R v))) ∈
      (P.controlled g).closedGraph (spectrum R) := by
  let G := (P.controlled g).closedGraph (spectrum R)
  exact graph_le_iff P g (S := G.comap (Double.diag B).toLinearMap)
    (((P.controlled g).closedGraph_closed (spectrum R)).preimage (Double.diag B).continuous)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z μ R Δ) {p : NormalizationTest} (ha : IsVanishingMesh a)
    (M : Unit.Model μ R p)

/-- No restriction on the support of the Schwartz test is needed for
identifying the closed operator. -/
theorem magnetic_graph (f : RealTest) :
    ((magneticMatrix h ha M).controlled (complexify f)).closedGraph (spectrum R) =
      Edge.graph R f := by
  refine le_antisymm ((graph_le_iff _ _ (Edge.graph_closed R f)).mpr ?_) ?_
  · intro v
    change Double.pair (GNS.vector R v)
      (magneticField h ha M (complexify f) (GNS.vector R v)) ∈ _
    rw [magnetic_word]
    exact Edge.letter_mem R f v
  · let C := (magneticMatrix h ha M).controlled (complexify f)
    intro z hz
    refine Edge.graph_induction R (P := fun w => w ∈ C.closedGraph (spectrum R))
      (C.closedGraph_closed (spectrum R)) (fun v => ?_) (Submodule.zero_mem _)
      (fun _ _ => Submodule.add_mem _) (fun c _ => Submodule.smul_mem _ c) hz
    rw [Edge.letterPair, ← magnetic_word h ha M f v]
    exact C.smooth_pair (spectrum R) (GNS.vector_smooth R Diamond.time v)

theorem magnetic_graph_iff (f : RealTest) (x y : GNS.space R) :
    Double.pair x y ∈ Edge.graph R f ↔
      x ∈ ((magneticMatrix h ha M).operator (complexify f)).closure.domain ∧
      magneticField h ha M (complexify f) x = y := by
  rw [← magnetic_graph h ha M f]
  exact ((magneticMatrix h ha M).controlled _).pair_mem_iff (spectrum R)

theorem magnetic_smooth_graph (f : RealTest) {x : GNS.space R} (hx : Smooth R x) :
    Double.pair x (magneticField h ha M (complexify f) x) ∈ Edge.graph R f := by
  rw [← magnetic_graph h ha M f]
  exact ((magneticMatrix h ha M).controlled _).smooth_pair (spectrum R) hx

/-- Affiliation in the original magnetic algebra of the given region
without adjoining any further generators. -/
theorem magnetic_affiliated {O : Set (Point 2)} {f : RealTest} (hf : Edge.Supported O f) :
    Schur.SymmetricGraph.Affiliated
      (((magneticMatrix h ha M).controlled (complexify f)).closedGraph (spectrum R))
      (Edge.localAlg R O) := by
  rw [magnetic_graph]
  exact fun _ hB => Edge.graph_preserved R hB hf

end StressTensor.IsingIII.RealTime.Chain
end
