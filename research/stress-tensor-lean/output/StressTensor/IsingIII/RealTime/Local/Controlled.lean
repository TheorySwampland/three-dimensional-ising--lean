module

public import StressTensor.IsingIII.RealTime.Local.Graph
public import StressTensor.IsingIII.RealTime.Schur.Wedge
public import StressTensor.IsingIII.RealTime.Chain.Graph
public import StressTensor.IsingIII.RealTime.Tensor
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Local commutation for symmetric operators reconstructed from
energy-band matrices. The weak identity and the product-domain
statement also hold away from the smooth core. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Local

open Schur UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain
open scoped InnerProductSpace

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} {M : VonNeumannAlgebra E}
    {A B : ℕ → ℕ → E →L[ℂ] E} {K L : ℕ → ℝ} {x y : E}
    (hU : PositiveSpectrum U) (hA : Controlled U A K) (hB : Controlled U B L)
    (hs : ∀ i l u v, ⟪u, A i l v⟫_ℂ = ⟪A l i u, v⟫_ℂ)
    (ht : ∀ i l u v, ⟪u, B i l v⟫_ℂ = ⟪B l i u, v⟫_ℂ)
    (ha : SymmetricGraph.Affiliated (hA.closedGraph hU) M)
    (hb : SymmetricGraph.Affiliated (hB.closedGraph hU) M.commutant)

include hs ht ha hb

theorem controlled_weak (hax : x ∈ (hA.op hU).closure.domain)
    (hbx : x ∈ (hB.op hU).closure.domain) (hay : y ∈ (hA.op hU).closure.domain)
    (hby : y ∈ (hB.op hU).closure.domain) :
    ⟪reconstruct A x, reconstruct B y⟫_ℂ = ⟪reconstruct B x, reconstruct A y⟫_ℂ :=
  weak (hA.symmetricGraph hU hs) (hB.symmetricGraph hU ht) ha hb
    ((hA.pair_mem_iff hU).mpr ⟨hax, rfl⟩) ((hB.pair_mem_iff hU).mpr ⟨hbx, rfl⟩)
    ((hA.pair_mem_iff hU).mpr ⟨hay, rfl⟩) ((hB.pair_mem_iff hU).mpr ⟨hby, rfl⟩)

theorem controlled_exchange (hax : x ∈ (hA.op hU).closure.domain)
    (hbx : x ∈ (hB.op hU).closure.domain)
    (hab : reconstruct B x ∈ (hA.op hU).closure.domain) :
    reconstruct A x ∈ (hB.op hU).closure.domain ∧
      reconstruct A (reconstruct B x) = reconstruct B (reconstruct A x) := by
  have h := exchange (hA.symmetricGraph hU hs) (hB.symmetricGraph hU ht) ha hb
    ((hA.pair_mem_iff hU).mpr ⟨hax, rfl⟩) ((hB.pair_mem_iff hU).mpr ⟨hbx, rfl⟩)
    ((hA.pair_mem_iff hU).mpr ⟨hab, rfl⟩)
  obtain ⟨hm, he⟩ := (hB.pair_mem_iff hU).mp h
  exact ⟨hm, he.symm⟩

theorem controlled (hx : SmoothVector U x) :
    reconstruct A (reconstruct B x) = reconstruct B (reconstruct A x) :=
  commute (hA.symmetricGraph hU hs) (hB.symmetricGraph hU ht) ha hb
    (hA.smooth_pair hU hx) (hB.smooth_pair hU hx)
    (hA.smooth_pair hU (hB.smooth hU hx)) (hB.smooth_pair hU (hA.smooth hU hx))

end Abstract

section Limit

open Filter UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} {x y : E}
    {A B : ℕ → ℕ → E →L[ℂ] E} {K : ℕ → ℝ}
    {ι κ : Type*} {l : Filter ι} {m : Filter κ} [l.NeBot] [m.NeBot]

theorem closed_limit (hU : PositiveSpectrum U) (hA : Controlled U A K)
    {u v : ι → E} (hu : Tendsto u l (𝓝 x)) (hv : Tendsto v l (𝓝 y))
    (h : ∀ᶠ i in l, SmoothVector U (u i) ∧ reconstruct A (u i) = v i) :
    reconstruct A x = y := by
  have hc : IsClosed ((hA.op hU).closure.graph : Set (E × E)) := hA.closed hU
  refine ((hA.closure_graph_iff hU).mp (hc.mem_of_tendsto (hu.prodMk_nhds hv) ?_)).2
  filter_upwards [h] with i hi
  change (u i, v i) ∈ (hA.op hU).closure.graph
  rw [← hi.2]
  exact hA.smooth_pair hU hi.1

/-- Pass to the two limits in succession. Strong convergence on smooth
vectors suffices, with no uniform bounds on either approximating family. -/
theorem commute_of_limits {C : ι → ℕ → ℕ → E →L[ℂ] E} {D : κ → ℕ → ℕ → E →L[ℂ] E}
    {L : ι → ℕ → ℝ} {N : κ → ℕ → ℝ}
    (hU : PositiveSpectrum U) (hB : Controlled U B K)
    (hC : ∀ i, Controlled U (C i) (L i)) (hD : ∀ j, Controlled U (D j) (N j))
    (h₁ : ∀ z, SmoothVector U z →
      Tendsto (fun i => reconstruct (C i) z) l (𝓝 (reconstruct A z)))
    (h₂ : ∀ z, SmoothVector U z →
      Tendsto (fun j => reconstruct (D j) z) m (𝓝 (reconstruct B z)))
    (hx : SmoothVector U x)
    (hc : ∀ᶠ i in l, ∀ᶠ j in m, reconstruct (C i) (reconstruct (D j) x) =
      reconstruct (D j) (reconstruct (C i) x)) :
    reconstruct A (reconstruct B x) = reconstruct B (reconstruct A x) := by
  symm
  refine closed_limit hU hB (h₁ x hx) (h₁ _ (hB.smooth hU hx)) ?_
  filter_upwards [hc] with i hi
  refine ⟨(hC i).smooth hU hx, Eq.symm ?_⟩
  refine closed_limit hU (hC i) (h₂ x hx) (h₂ _ ((hC i).smooth hU hx)) ?_
  exact hi.mono fun j hj => ⟨(hD j).smooth hU hx, hj⟩

end Limit

open QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT
open StressTensor.IsingIII.RealTime.Oscillation (complexify)
open scoped SchwartzMap

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}

variable {x : GNS.space R}

theorem wedge (h : IsMagneticCFTLimit ν z μ R Δ) (e : Circle) (b : Point 2)
    {A B : ℕ → ℕ → GNS.space R →L[ℂ] GNS.space R} {K L : ℕ → ℝ}
    (hA : Controlled (evolution R) A K) (hB : Controlled (evolution R) B L)
    (hs : ∀ i l u v, ⟪u, A i l v⟫_ℂ = ⟪A l i u, v⟫_ℂ)
    (ht : ∀ i l u v, ⟪u, B i l v⟫_ℂ = ⟪B l i u, v⟫_ℂ)
    (h₁ : SymmetricGraph.Affiliated (hA.closedGraph (spectrum R))
      (Edge.localAlg R (Schur.region e b)))
    (h₂ : SymmetricGraph.Affiliated (hB.closedGraph (spectrum R))
      (Edge.localAlg R (Schur.opposite e b)))
    (hx : Smooth R x) :
    reconstruct A (reconstruct B x) = reconstruct B (reconstruct A x) := by
  rw [← Schur.duality h e b] at h₂
  exact controlled (spectrum R) hA hB hs ht h₁ h₂ hx

variable (D : Source h p ha) (M : Unit.Model μ R p)

/-- In the magnetic case the second affiliation follows directly from
the defining magnetic graph of the test. -/
theorem tensor_magnetic_of_affiliated (f : Window) (g : RealTest) (e : Circle) (b : Point 2)
    (hf : SymmetricGraph.Affiliated ((D.tensor_controlled M f).closedGraph (spectrum R))
      (Edge.localAlg R (Schur.region e b)))
    (hg : Edge.Supported (Schur.opposite e b) g) (hx : Smooth R x) :
    D.tensorField M f (Chain.magneticField h ha M (complexify g) x) =
      Chain.magneticField h ha M (complexify g) (D.tensorField M f x) :=
  wedge h e b (D.tensor_controlled M f) ((Chain.magneticMatrix h ha M).controlled (complexify g))
    (D.tensor_hermitian M f) ((Chain.magneticMatrix_hermitian h ha M).smear
      (f := complexify g) (g := complexify g) (fun q => (Complex.conj_ofReal (g q)).symm))
    hf (Chain.magnetic_affiliated h ha M hg) hx

theorem tensor_tensor_of_affiliated (f g : Window) (e : Circle) (b : Point 2)
    (hf : SymmetricGraph.Affiliated ((D.tensor_controlled M f).closedGraph (spectrum R))
      (Edge.localAlg R (Schur.region e b)))
    (hg : SymmetricGraph.Affiliated ((D.tensor_controlled M g).closedGraph (spectrum R))
      (Edge.localAlg R (Schur.opposite e b)))
    (hx : Smooth R x) :
    D.tensorField M f (D.tensorField M g x) = D.tensorField M g (D.tensorField M f x) :=
  wedge h e b (D.tensor_controlled M f) (D.tensor_controlled M g)
    (D.tensor_hermitian M f) (D.tensor_hermitian M g) hf hg hx

open Filter
open scoped Topology

/-- A common cutoff in the original spacetime coordinates. -/
def bump : ContDiffBump (0 : Point 2) := ⟨1, 2, one_pos, one_lt_two⟩

def cut (ε : ℝ) (f : RealTest) : RealTest :=
  SchwartzMap.smulLeftCLM ℝ (fun x => bump (ε • x)) f

theorem cut_support {ε : ℝ} (hε : ε ≠ 0) (f : RealTest) :
    HasCompactSupport (⇑(cut ε f)) ∧ tsupport (⇑(cut ε f)) ⊆ tsupport (⇑f) := by
  have hc : HasCompactSupport (fun x => bump (ε • x)) := bump.hasCompactSupport.comp_smul hε
  rw [cut, SchwartzMap.smulLeftCLM_apply
    (hc.hasTemperateGrowth (bump.contDiff.comp (contDiff_const_smul _)))]
  exact ⟨hc.smul_right, tsupport_smul_subset_right _ _⟩

theorem cut_limit (f : RealTest) : Tendsto (fun ε => cut ε f) (𝓝[≠] 0) (𝓝 f) :=
  (SchwartzMap.tendsto_smulLeftCLM_comp_smul bump.contDiff bump.hasCompactSupport
    bump.eventuallyEq_one f).mono_left nhdsWithin_le_nhds

def cutWindow (ε : ℝ) (f : Window) : Window := fun i => cut ε (f i)

theorem cut_window_limit (f : Window) :
    Tendsto (fun ε => cutWindow ε f) (𝓝[≠] 0) (𝓝 f) :=
  tendsto_pi_nhds.mpr fun i => cut_limit (f i)

theorem tensor_limit (f : Window) (hx : Smooth R x) :
    Tendsto (fun ε => D.tensorField M (cutWindow ε f) x) (𝓝[≠] 0) (𝓝 (D.tensorField M f x)) := by
  simp_rw [← D.tensorTest_apply M _ hx]
  exact ((D.tensorTest M hx).continuous.tendsto f).comp (cut_window_limit f)

theorem tensor_add (f g : Window) (hx : Smooth R x) :
    D.tensorField M (f+g) x = D.tensorField M f x + D.tensorField M g x := by
  simp_rw [← D.tensorTest_apply M _ hx]
  exact map_add _ _ _

theorem tensor_vector_add (f : Window) {y : GNS.space R} (hx : Smooth R x) (hy : Smooth R y) :
    D.tensorField M f (x+y) = D.tensorField M f x + D.tensorField M f y :=
  (D.tensor_controlled M f).reconstruct_add (spectrum R) hx hy

variable (h : IsMagneticCFTLimit ν z μ R Δ) (ha : IsVanishingMesh a) (M : Unit.Model μ R p)

theorem magnetic_limit (f : RealTest) (hx : Smooth R x) :
    Tendsto (fun ε => Chain.magneticField h ha M (complexify (cut ε f)) x)
      (𝓝[≠] 0) (𝓝 (Chain.magneticField h ha M (complexify f) x)) :=
  (((Chain.magneticMatrix h ha M).test_continuous hx).comp complexify.continuous).tendsto f
    |>.comp (cut_limit f)

theorem magnetic_add (f g : RealTest) (hx : Smooth R x) :
    Chain.magneticField h ha M (complexify (f+g)) x =
      Chain.magneticField h ha M (complexify f) x + Chain.magneticField h ha M (complexify g) x := by
  rw [map_add]
  exact (Chain.magneticMatrix h ha M).test_add _ _ hx

theorem magnetic_vector_add (f : RealTest) {y : GNS.space R}
    (hx : Smooth R x) (hy : Smooth R y) :
    Chain.magneticField h ha M (complexify f) (x+y) =
      Chain.magneticField h ha M (complexify f) x + Chain.magneticField h ha M (complexify f) y :=
  (Chain.magneticMatrix h ha M).field_add _ hx hy

end StressTensor.IsingIII.RealTime.Local
end
