module

public import StressTensor.IsingIII.FieldIdentity.Forward
public import StressTensor.IsingIII.FieldIdentity.Translate
public import StressTensor.IsingIII.FieldIdentity.Reverse.Main

/-! # Recovering the entire candidate graph by time smoothing -/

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
    {r : ℝ} (hr : Detects h s.points (bT D M) (r : ℂ))
    {f : ComplexWindow} (hf : ∀ k, HasCompactSupport ⇑(f k))

include hr hf

/-- Only a smooth vector is moved to the formal adjoint side.
The original candidate input stays fixed as the window varies. -/
theorem Candidate.time_pair (x : J.domain) (y : (D.joint M).domain) (t : ℝ) :
    ⟪(r : ℂ) • smearOp (D.joint M) stressLabel (conjugateWindow f) y,
        (evolution R).U t x.val⟫_ℂ =
      ⟪y.val, moved J S f x t⟫_ℂ := by
  let g := timeShift (-t) f
  have hg : ∀ k, HasCompactSupport ⇑(conjugateWindow g k) :=
    fun k => conjugate_compact (timeShift_compact hf (-t) k)
  have he := formal_closure_left (smearOp_formal s.regular s.self g)
    (smearOp_closable s.regular s.self (conjugateWindow g))
  let z : (D.joint M).domain :=
    ⟨(evolution R).U (-t) y.val, Average.time_smooth (U := evolution R) y.property (-t)⟩
  have hq := graph_pairing he (s.smooth_pair D M hr hg z) ((smearOp J S g).mem_graph x)
  unfold moved
  rw [Band.time_inner, Band.time_inner, map_smul]
  erw [original_timeShift, timeShift_conjugate]
  exact hq

/-- Time smoothing recovers a pair of the closed reference graph from
every pair on the given joint domain, even for a vanishing scalar. -/
theorem Candidate.graph_pair (x : J.domain) :
    (x.val, smearOp J S f x) ∈
      ((r : ℂ) • smearOp (D.joint M) stressLabel f).graph.topologicalClosure := by
  refine graph_mem_of_time_smoothing (evolution R) (domain_dense R)
    (fun _ hu => hu) (moved_continuous s.regular f x) (moved_zero f x) ?_
  intro z hz
  let y : (D.joint M).domain := ⟨z,hz⟩
  refine ⟨(r : ℂ) • smearOp (D.joint M) stressLabel (conjugateWindow f) y,
    ?_, s.time_pair D M hr hf x y⟩
  intro u
  have he := formal_scale (original_formal D M f) (r : ℂ)
  rw [Complex.conj_ofReal] at he
  exact (he y u).symm

theorem Candidate.candidate_le :
    (smearOp J S f).closure ≤ ((r : ℂ) • smearOp (D.joint M) stressLabel f).closure := by
  apply LinearPMap.le_of_le_graph
  rw [← (smearOp_closable s.regular s.self f).graph_closure_eq_closure_graph,
    ← (original_closable D M f (r : ℂ)).graph_closure_eq_closure_graph]
  apply Submodule.isClosed_topologicalClosure _ |>.closure_subset_iff.mpr
  intro p hp
  obtain ⟨x,rfl⟩ := (smearOp J S f).mem_graph_iff'.mp hp
  exact s.graph_pair D M hr hf x

theorem Candidate.closure_eq :
    (smearOp J S f).closure = ((r : ℂ) • smearOp (D.joint M) stressLabel f).closure :=
  le_antisymm (s.candidate_le D M hr hf) (s.original_le D M hr hf)

end StressTensor.IsingIII.FieldIdentity
