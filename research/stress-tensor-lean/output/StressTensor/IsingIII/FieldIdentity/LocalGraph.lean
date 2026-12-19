module

public import StressTensor.IsingIII.FieldIdentity.Approx
public import StressTensor.IsingIII.FieldIdentity.Polynomial
public import StressTensor.IsingIII.FieldIdentity.Smoothing.Main
public import StressTensor.IsingIII.RealTime.Tensor
public import StressTensor.IsingIII.RealTime.Chain.Recognition
public import StressTensor.IsingIII.DoubleCone.Magnetic.Graph

/-! # Local word cores for the actual magnetic and stress operators -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.FieldIdentity

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped InnerProductSpace Topology ComplexConjugate

open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.RealTime
open UniqueCFT.Diamond.Domain

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ} {O : Set (Point 2)}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}

/-- Local words approximate a smooth vector simultaneously in every
shifted-generator graph, using only the original magnetic reconstruction. -/
theorem polynomial_graphCore (hR : IsWightmanReconstruction μ R)
    (ho : IsOpen O) (hn : O.Nonempty) :
    Band.GraphCore (evolution R) (polynomial R O : Set (GNS.space R)) := by
  obtain ⟨V, hv, hne, hmove⟩ := polynomial_buffer R Diamond.time ho hn
  exact graphCore_of_local_orbits (polynomial_dense hR hv hne)
    (fun _ hx => polynomial_smooth R Diamond.time hx) hmove

theorem polynomial_le_domain (R : WightmanFamily 2) (O : Set (Point 2)) :
    polynomial R O ≤ RealTime.domain R :=
  fun _ hx => polynomial_smooth R Diamond.time hx

/-- The list labelling an input also labels its graph pair. -/
def wordPairs (R : WightmanFamily 2) (O : Set (Point 2))
    (Y : List RealTest → GNS.space R) : Set (GNS.space R × GNS.space R) :=
  {q | ∃ v, LocalWord O v ∧ q = (GNS.vector R v, Y v)}

theorem span_first (R : WightmanFamily 2) (O : Set (Point 2))
    (Y : List RealTest → GNS.space R) :
    Submodule.span ℂ (Prod.fst '' wordPairs R O Y) = polynomial R O := by
  unfold polynomial
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨v, hv, rfl⟩
  rintro ⟨v, hv, rfl⟩
  exact ⟨_, ⟨v, hv, rfl⟩, rfl⟩

theorem graph_from_words {A : GNS.space R →ₗ.[ℂ] GNS.space R}
    (hA : A.IsClosable) (happ : Approx A (polynomial R O)) (Y : List RealTest → GNS.space R)
    (hy : ∀ v, LocalWord O v → (GNS.vector R v, Y v) ∈ A.graph) :
    A.closure.graph = (Submodule.span ℂ (wordPairs R O Y)).topologicalClosure ∧
      A.closure.HasCore (polynomial R O) := by
  refine graph_and_core hA ?_ (span_first R O Y) happ
  rintro _ ⟨v, hv, rfl⟩
  exact hy v hv

theorem approx_of_loss (hR : IsWightmanReconstruction μ R) (ho : IsOpen O) (hn : O.Nonempty)
    {A : GNS.space R →ₗ.[ℂ] GNS.space R} (hA : A.domain = RealTime.domain R)
    {k : ℕ} {C : ℝ} (hb : ∀ x : A.domain, ‖A x‖ ≤ C * graphNorm (R := R) k x.val) :
    Approx A (polynomial R O) :=
  approx_of_graphCore (fun x => by rw [hA]; rfl) (polynomial_graphCore hR ho hn)
    (k := k) (C := C) hb

section Tensor
variable (D : Source h p ha) (M : RealTime.Unit.Model μ R p) (f : Window)

theorem tensor_approx (ho : IsOpen O) (hn : O.Nonempty) :
    Approx (D.tensorOp M f) (polynomial R O) :=
  approx_of_loss h.2.1.reconstruction ho hn (D.tensor_domain M f)
    (k := 3) (C := D.tensorCost 0 * RealTime.seminorm 0 f)
    (fun x => D.tensor_loss M f (ξ := x.val) x.property 0)

theorem tensor_word_graph (ho : IsOpen O) (hn : O.Nonempty) :
    (D.tensorOp M f).closure.graph =
      (Submodule.span ℂ {q | ∃ v, LocalWord O v ∧
        q = (GNS.vector R v, D.tensorField M f (GNS.vector R v))}).topologicalClosure :=
  (graph_from_words (D.tensor_closable M f) (tensor_approx D M f ho hn)
    (fun v => D.tensorField M f (GNS.vector R v))
    (fun v _ => (D.tensorOp M f).mem_graph ⟨_, GNS.vector_smooth R Diamond.time v⟩)).1

theorem tensor_hasCore (ho : IsOpen O) (hn : O.Nonempty) :
    (D.tensorOp M f).closure.HasCore (polynomial R O) :=
  (tensor_approx D M f ho hn).core (D.tensor_closable M f) (polynomial_le_domain R O)

end Tensor

open RealTime.Oscillation (complexify)
open RealTime.Chain

variable (h ha) (M : RealTime.Unit.Model μ R p) (f : RealTest)

/-- The smeared magnetic matrix operator acting on smooth inputs has a
core of words with all their tests in any prescribed nonempty open set. -/
theorem magnetic_word_graph (ho : IsOpen O) (hn : O.Nonempty) :
    ((magneticMatrix h ha M).operator (complexify f)).closure.graph =
      (Submodule.span ℂ {q | ∃ v, LocalWord O v ∧
        q = (GNS.vector R v, GNS.vector R (f :: v))}).topologicalClosure ∧
    ((magneticMatrix h ha M).operator (complexify f)).closure.HasCore (polynomial R O) := by
  let P := magneticMatrix h ha M
  let A := P.operator (complexify f)
  have hap : Approx A (polynomial R O) := by
    apply approx_of_loss h.2.1.reconstruction ho hn (A := A) (k := 3)
      (C := P.constant 0 * Oscillation.testSize 5 (complexify f)) rfl
    intro x
    exact P.loss (complexify f) (ξ := x.val) x.property 0
  apply graph_from_words (P.closable (complexify f)) hap (fun v => GNS.vector R (f :: v))
  intro v _
  rw [← magnetic_word h ha M f v]
  exact A.mem_graph ⟨GNS.vector R v, GNS.vector_smooth R Diamond.time v⟩

/-- The graph in the original magnetic net agrees with the local span
and with the closure of the smooth-domain magnetic operator. -/
theorem magnetic_local_graph (h : IsMagneticCFTLimit ν z μ R Δ) (ha : IsVanishingMesh a)
    (M : RealTime.Unit.Model μ R p) (f : RealTest) (ho : IsOpen O) (hn : O.Nonempty) :
    DoubleCone.Magnetic.graph R f = (Submodule.span ℂ {q | ∃ v, LocalWord O v ∧
      q = (GNS.vector R v, GNS.vector R (f :: v))}).topologicalClosure := by
  let A := (magneticMatrix h ha M).operator (complexify f)
  apply le_antisymm
  · rw [DoubleCone.Magnetic.graph_eq, ← (magnetic_word_graph h ha M f ho hn).1,
      ← ((magneticMatrix h ha M).closable (complexify f)).graph_closure_eq_closure_graph]
    apply Submodule.topologicalClosure_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨v, rfl⟩
    change (GNS.vector R v, GNS.vector R (f :: v)) ∈ A.graph
    rw [← magnetic_word h ha M f v]
    exact A.mem_graph ⟨GNS.vector R v, GNS.vector_smooth R Diamond.time v⟩
  refine (DoubleCone.Magnetic.graph_closed R f).closure_subset_iff.mpr ?_
  change Submodule.span ℂ (wordPairs R O (fun v => GNS.vector R (f :: v))) ≤
    DoubleCone.Magnetic.graph R f
  apply Submodule.span_le.mpr
  rintro _ ⟨v, _, rfl⟩
  exact DoubleCone.Magnetic.letter_mem R f v

theorem magnetic_graph_operator :
    DoubleCone.Magnetic.graph R f = ((magneticMatrix h ha M).operator (complexify f)).closure.graph := by
  rw [magnetic_local_graph h ha M f isOpen_univ Set.univ_nonempty,
    (magnetic_word_graph h ha M f isOpen_univ Set.univ_nonempty).1]

end StressTensor.IsingIII.FieldIdentity
