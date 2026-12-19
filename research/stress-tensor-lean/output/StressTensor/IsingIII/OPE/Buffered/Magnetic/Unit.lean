module

public import StressTensor.IsingIII.RealTime.Unit.Plane
public import UniqueCFT.Field.Spectrum.Minkowski
import IsingI.Cluster

/-! Change the normalization of every magnetic letter before identifying
the ordered Euclidean vector with its projected plane record. A single
joint test represents both words under the Fourier–Laplace matching. -/

@[expose] public section
namespace StressTensor.IsingIII.OPE.Buffered.Magnetic

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {p : NormalizationTest} {a : ℕ → ℝ}

/-- On a homogeneous joint test, the normalization still acts once
per letter. The two joint maps may use different Euclidean partners. -/
theorem unit_joint (M : RealTime.Unit.Model μ R p) {E E' : Wick.Euclidean 2}
    (P : Wick.Pair E R) (Q : Wick.Pair E' M.S) {n : ℕ} (φ : Test 2 n) :
    M.J (P.joint n φ) = (Joint.probeScale μ p : ℂ) ^ n • Q.joint n φ := by
  let A := M.J.toContinuousLinearEquiv.toContinuousLinearMap.comp (P.joint n)
  let B := (Joint.probeScale μ p : ℂ) ^ n • Q.joint n
  change A φ = B φ
  refine (isClosed_eq A.continuous B.continuous).closure_subset_iff.mpr
    ?_ (IsingI.schwartzTensorDensity n φ)
  intro ψ hψ
  change A ψ = B ψ
  induction hψ using Submodule.span_induction with
  | mem ψ hψ =>
    obtain ⟨f,hf⟩ := hψ
    change M.J (P.joint n ψ) = (Joint.probeScale μ p : ℂ) ^ n • Q.joint n ψ
    rw [P.joint_ofFn f ψ hf, Q.joint_ofFn f ψ hf, M.word, List.length_ofFn]
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul c x _ hx => rw [map_smul, map_smul, hx]

/-- Both reconstructions use exactly the same ordered source. This
also includes the vacuum, for which the scale factor is one. -/
theorem unit_word (h : IsMagneticCFTLimit ν z μ R Δ) (M : RealTime.Unit.Model μ R p)
    {n : ℕ} (u : OrderedTest n) :
    M.J ((Wick.actualPair h.2.1.reconstruction).word u) =
      (Joint.probeScale μ p : ℂ) ^ n • (Wick.actualPair M.reconstruction).word u := by
  obtain ⟨φ,hφ⟩ := Wick.matches_exists (Wick.orderedSource u)
  have hw := unit_joint M (Wick.actualPair h.2.1.reconstruction)
    (Wick.actualPair M.reconstruction) φ
  rw [Wick.Pair.joint_eq_ket _ hφ, Wick.Pair.joint_eq_ket _ hφ] at hw
  exact hw

/-- The plane record of the physical magnetic word in the variance law. -/
theorem identification_word (h : IsMagneticCFTLimit ν z μ R Δ)
    (M : RealTime.Unit.Model μ R p) (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    {n : ℕ} (u : OrderedTest n) :
    M.identification hμ ((Wick.actualPair h.2.1.reconstruction).word u) =
      (Joint.probeScale μ p : ℂ) ^ n • Wick.record hμ ⟨n,u⟩ := by
  rw [M.identification_apply, unit_word h M u, map_smul, Wick.identification_word]

end StressTensor.IsingIII.OPE.Buffered.Magnetic
