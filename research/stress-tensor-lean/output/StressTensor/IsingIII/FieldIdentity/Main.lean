module

public import StressTensor.IsingIII.FieldIdentity.Backward

/-! # The unique real multiple and the common local graph core -/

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

/-- A real test suffices to distinguish two scalar multiples of the
closed tensor family, even when one scalar is zero. -/
theorem original_unique (hb : ∃ i j, bT D M i j ≠ 0) {c d : ℂ}
    (he : ∀ f : Window, (∀ k, HasCompactSupport ⇑(f k)) →
      (c • D.tensorOp M f).closure = (d • D.tensorOp M f).closure) : c = d := by
  obtain ⟨f,hf,hn⟩ := tensor_vacuum_ne D M hb
  have hv (a : ℂ) : (GNS.vacuum R, a • D.tensorField M f (GNS.vacuum R)) ∈
      (a • D.tensorOp M f).closure.graph :=
    LinearPMap.le_graph_of_le (a • D.tensorOp M f).le_closure
      ((a • D.tensorOp M f).mem_graph ⟨_, GNS.vector_smooth R Diamond.time []⟩)
  have hc := hv c
  rw [he f hf] at hc
  exact smul_left_injective ℂ hn ((d • D.tensorOp M f).closure.mem_graph_snd_inj hc (hv d) rfl)

theorem Candidate.real_closure_eq {r : ℝ} (hr : Detects h s.points (bT D M) (r : ℂ))
    {f : Window} (hf : ∀ k, HasCompactSupport ⇑(f k)) :
    (smearOp J S (realWindow f)).closure = ((r : ℂ) • D.tensorOp M f).closure := by
  rw [s.closure_eq D M hr (realWindow_compact hf), original_realWindow]

/-- The real-window conclusion in terms of the original stress operator. -/
theorem Candidate.unique_real_closure (hd : ∃! c, Detects h s.points (bT D M) c) :
    ∃! r : ℝ, ∀ f : Window, (∀ k, HasCompactSupport ⇑(f k)) →
      (smearOp J S (realWindow f)).closure = ((r : ℂ) • D.tensorOp M f).closure := by
  obtain ⟨r, hr, _⟩ := s.real_detection D M hd
  refine ⟨r, fun _ hf => s.real_closure_eq D M hr hf, fun d he => ?_⟩
  exact Complex.ofReal_injective (original_unique D M (detects_nonzero hd) fun f hf =>
    (he f hf).symm.trans (s.real_closure_eq D M hr hf))

/-- State-to-field implication. The hypothesis compares the exterior
point measurements alone. The unique scalar works simultaneously for
all compact complex tensor windows on the two original domains. -/
theorem Candidate.unique_closure (hd : ∃! c, Detects h s.points (bT D M) c) :
    ∃! r : ℝ, ∀ f : ComplexWindow, (∀ k, HasCompactSupport ⇑(f k)) →
      (smearOp J S f).closure = ((r : ℂ) • smearOp (D.joint M) stressLabel f).closure := by
  obtain ⟨r, hr, _⟩ := s.real_detection D M hd
  refine ⟨r, fun _ hf => s.closure_eq D M hr hf, fun d he => ?_⟩
  apply Complex.ofReal_injective
  apply original_unique D M (detects_nonzero hd)
  intro f hf
  rw [← original_realWindow D M f]
  exact (he _ (realWindow_compact hf)).symm.trans (s.closure_eq D M hr (realWindow_compact hf))

/-- Every nonempty open region gives a common local polynomial core
for the candidate and the reference, before or after scaling. -/
theorem Candidate.common_core {r : ℝ} (hr : Detects h s.points (bT D M) (r : ℂ))
    {f : ComplexWindow} (hf : ∀ k, HasCompactSupport ⇑(f k)) {O : Set (Point 2)}
    (ho : IsOpen O) (hn : O.Nonempty) :
    (smearOp J S f).closure.HasCore (polynomial R O) ∧
      ((r : ℂ) • smearOp (D.joint M) stressLabel f).closure.HasCore (polynomial R O) ∧
      (smearOp (D.joint M) stressLabel f).closure.HasCore (polynomial R O) := by
  rw [s.closure_eq D M hr hf]
  have hp := original_core D M f (r : ℂ) ho hn
  refine ⟨hp,hp,?_⟩
  simpa only [one_smul] using original_core D M f 1 ho hn

end StressTensor.IsingIII.FieldIdentity
