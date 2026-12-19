module

public import StressTensor.IsingIII.StarCore.Basic
public import StressTensor.IsingIII.StarCore.Crossing
public import StressTensor.IsingIII.StarCore.Boost.Main
public import StressTensor.IsingIII.RealTime.Unit.Wedge
import UniqueCFT.Conformal.Spectrum.Actual
import Mathlib.Tactic.Module

/-! The ordered magnetic words and their real boosts determine the full
real wedge space. The sum and the difference of a Tomita graph pair
are approximated there and recombined in the real span of word pairs. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.StarCore

open Filter UniqueCFT UniqueCFT.GNS.Spectrum
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ComplexConjugate InnerProductSpace
open UniqueCFT.Modular UniqueCFT.Modular.Bisognano

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ}

theorem wedge_alg (R : WightmanFamily 2) : Edge.localAlg R DoubleCone.wedge = right R := by
  have he : DoubleCone.wedge = Diamond.nullFrame ⁻¹' Geometry.Wedge.region 0 :=
    Set.ext fun _ => wedge_mem.symm
  rw [he]
  rfl

variable (h : IsMagneticCFTLimit ν z μ R Δ)
include h

/-- A closed real subspace containing all real boosts of ordered words
contains the standard real space of the original right wedge algebra. -/
theorem wedge_real (D : ClosedSubmodule ℝ (GNS.space R))
    (hd : ∀ {n : ℕ} (u : GNS.WedgeWord n) (t : ℝ), boostUnitary R 0 t (u.vector R) ∈ D) :
    localSpace (right R) (GNS.vacuum R) ≤ D := by
  have hp := Wick.actualPair h.2.1.reconstruction
  have hl := (RealTime.Unit.wedge_duality h).symm.le
  exact crossing_core (wedgeSpace hp hl) D hp.total_wedge_words
    (fun u : Σ n, GNS.WedgeWord n => continuation hp u.2)
    (fun u => crossing hp hl u.2) (fun u => continuation_zero hp u.2)
    (fun u t => by rw [continuation_lower]; exact hd u.2 t)

/-- Each real wedge vector can be approximated with the conjugate
coefficient on the second copy, even for a nonreal scalar. -/
theorem pair_real (c : ℂ) {x : GNS.space R} (hx : x ∈ localSpace (right R) (GNS.vacuum R)) :
    (c • x, conj c • x) ∈ (pairSpan R DoubleCone.wedge).topologicalClosure := by
  let H := (pairSpan R DoubleCone.wedge).topologicalClosure
  let U := (c • ContinuousLinearMap.id ℂ (GNS.space R)).prod
    (conj c • ContinuousLinearMap.id ℂ (GNS.space R))
  let D : ClosedSubmodule ℝ (GNS.space R) :=
    ⟨H.comap (U.restrictScalars ℝ).toLinearMap,
      ((pairSpan R DoubleCone.wedge).isClosed_topologicalClosure.preimage U.continuous)⟩
  refine wedge_real h D ?_ hx
  intro n u t
  obtain ⟨w, hw, he, hr⟩ := boost_word R u t
  rw [he]
  have hm := pair_mem R hw c
  rw [hr] at hm
  exact (pairSpan R DoubleCone.wedge).le_topologicalClosure hm

/-- Pass from the two real components of the Tomita graph to a pair
of magnetic polynomials with conjugated coefficients and reversed words. -/
theorem pair_of_graph {x y : GNS.space R} {S : StandardSubspace (GNS.space R)}
    (hs : S.toClosedSubmodule = localSpace (right R) (GNS.vacuum R)) (hg : Graph S x y) :
    (x,y) ∈ (pairSpan R DoubleCone.wedge).topologicalClosure := by
  obtain ⟨hx, hy⟩ := hg
  rw [hs] at hx hy
  obtain ⟨z, hz, he⟩ := mem_mulI_iff.mp hy
  have hu := pair_real h 1 hx
  have hv := pair_real h Complex.I hz
  rw [map_one, one_smul] at hu
  rw [Complex.conj_I, neg_smul, ← he] at hv
  let H := (pairSpan R DoubleCone.wedge).topologicalClosure
  have hw := H.smul_mem (1/2 : ℝ) (H.add_mem hu hv)
  have hh : (1/2 : ℝ) • ((x + y, x + y) + (x - y, -(x - y))) = (x,y) := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add] <;> module
  rwa [hh] at hw

/-- Paired approximation in the physical right wedge, including for
nonsymmetric local products. -/
theorem wedge_core : HasPairCore R DoubleCone.wedge := by
  intro x y hxy
  rw [wedge_alg] at hxy
  have hs := right_standard (Wick.actualPair h.2.1.reconstruction)
    (RealTime.Unit.wedge_duality h).symm.le
  exact pair_of_graph h rfl (Diamond.graph_of_local_pair hs.1 hs.2 hxy)

end StressTensor.IsingIII.StarCore
end
