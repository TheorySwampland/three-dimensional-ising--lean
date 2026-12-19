module

public import StressTensor.IsingIII.FieldIdentity.Intersection
public import StressTensor.IsingIII.FieldIdentity.LocalGraph

/-! # From the magnetic graph core to inclusion on all smooth inputs -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.FieldIdentity

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped InnerProductSpace Topology ComplexConjugate

open QFTInfra.WightmanAxiom (JointField JointDistribution JointSpectralSupport IsAffiliated)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.RealTime
open StressTensor.IsingIII.RealTime.Oscillation (complexify)
open scoped SchwartzMap

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
    {Λ : Type*} {J : JointField 2 (GNS.space R) Λ} {S : JointField.TensorLabel 2 Λ}

variable (s : Candidate J S) (D : Source h p ha) (M : RealTime.Unit.Model μ R p)

/-- Sum the nine component estimates on one smooth input. The estimate
is only for the reference stress tensor. -/
theorem original_approx (f : ComplexWindow) {O : Set (Point 2)} (ho : IsOpen O)
    (hn : O.Nonempty) :
    Approx (smearOp (D.joint M) stressLabel f) (polynomial R O) := by
  refine approx_of_loss h.2.1.reconstruction ho hn rfl (k := 3)
    (C := ∑ k : Index, (D.letter M (some k)).constant 0 * Oscillation.testSize 5 (f k)) ?_
  intro x
  rw [smearOp_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  exact D.joint_loss M (some k) (f k) x 0

theorem original_core (f : ComplexWindow) (c : ℂ)
    {O : Set (Point 2)} (ho : IsOpen O) (hn : O.Nonempty) :
    (c • smearOp (D.joint M) stressLabel f).closure.HasCore (polynomial R O) :=
  ((original_approx D M f ho hn).scale c).core (original_closable D M f c)
    (polynomial_le_domain R O)

variable {r : ℝ} (hr : Detects h s.points (bT D M) (r : ℂ))
    {f : ComplexWindow} (hf : ∀ k, HasCompactSupport ⇑(f k))

include hr hf in
/-- The reference graph only needs to be compared on magnetic
polynomials in the candidate domain. -/
theorem Candidate.original_le :
    ((r : ℂ) • smearOp (D.joint M) stressLabel f).closure ≤ (smearOp J S f).closure := by
  apply ((original_approx D M f isOpen_univ Set.univ_nonempty).scale (r : ℂ)).closure_le
    (smearOp_closable s.regular s.self f)
  intro x hx
  let y : J.domain := ⟨x.val, s.magnetic hx⟩
  have he := s.smear_intersection D M hr hf y x rfl
  rw [Complex.conj_ofReal] at he
  apply LinearPMap.le_graph_of_le (smearOp J S f).le_closure
  exact (smearOp J S f).mem_graph_iff.mpr ⟨y,rfl,he⟩

include hr hf in
theorem Candidate.smooth_pair (x : (D.joint M).domain) :
    (x.val, (r : ℂ) • smearOp (D.joint M) stressLabel f x) ∈ (smearOp J S f).closure.graph :=
  let A := (r : ℂ) • smearOp (D.joint M) stressLabel f
  LinearPMap.le_graph_of_le (s.original_le D M hr hf)
    (LinearPMap.le_graph_of_le A.le_closure (A.mem_graph x))

end StressTensor.IsingIII.FieldIdentity
