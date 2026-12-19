module

public import StressTensor.IsingIII.FieldIdentity.Window
public import StressTensor.IsingIII.FieldIdentity.Nonzero.Main

/-! # Reality of the detected coefficient and common matrix elements -/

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
    {c : ℂ} (hd : Detects h s.points (bT D M) c)

include hd in
theorem Candidate.smear_vacuum {f : ComplexWindow} (hf : ∀ k, HasCompactSupport ⇑(f k)) :
    smearOp J S f J.vacuum =
      c • smearOp (D.joint M) stressLabel f (D.joint M).vacuum := by
  erw [smearOp_apply, smearOp_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => s.component_vacuum D M hd k.1 k.2 (hf k)

include hd in
theorem Candidate.smear_intersection {f : ComplexWindow} (hf : ∀ k, HasCompactSupport ⇑(f k))
    (x : J.domain) (y : (D.joint M).domain) (hxy : x.val = y.val) :
    smearOp J S f x = conj c • smearOp (D.joint M) stressLabel f y := by
  have hx : Smooth R x.val := hxy.symm ▸ (show Smooth R y.val from y.property)
  erw [smearOp_apply, smearOp_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [s.component_intersection D M hd k.1 k.2 (hf k) x hx, hxy]
  rfl

theorem original_real_vacuum (f : Window) :
    smearOp (D.joint M) stressLabel (realWindow f) (D.joint M).vacuum =
      D.tensorField M f (GNS.vacuum R) := by
  erw [smearOp_apply]
  exact D.joint_tensor M f (D.joint M).vacuum

include hd in
/-- A single compact real window with a nonzero vacuum vector forces
the scalar found by complex point detection to be real. -/
theorem Candidate.coefficient_real (hb : ∃ i j, bT D M i j ≠ 0) :
    (c.re : ℂ) = c := by
  obtain ⟨f, hf, hn⟩ := tensor_vacuum_ne D M hb
  have he := (s.smear_intersection D M hd (realWindow_compact hf) J.vacuum
    (D.joint M).vacuum s.vacuum).symm.trans (s.smear_vacuum D M hd (realWindow_compact hf))
  rw [original_real_vacuum] at he
  exact Complex.conj_eq_iff_re.mp (smul_left_injective ℂ hn he)

variable {r : ℝ}

theorem Candidate.matrix_element (hr : Detects h s.points (bT D M) (r : ℂ))
    {f : ComplexWindow} (hf : ∀ k, HasCompactSupport ⇑(f k))
    (ξ : GNS.space R) (x : J.domain) (y : (D.joint M).domain) (hxy : x.val = y.val) :
    ⟪ξ, smearOp J S f x⟫_ℂ =
      (r : ℂ) * ⟪ξ, smearOp (D.joint M) stressLabel f y⟫_ℂ := by
  rw [s.smear_intersection D M hr hf x y hxy, Complex.conj_ofReal, inner_smul_right]

/-- The point-side uniqueness hypothesis is used only here to rule out
a vanishing reference tensor and to choose the real coefficient. -/
theorem Candidate.real_detection (hd : ∃! c, Detects h s.points (bT D M) c) :
    ∃! r : ℝ, Detects h s.points (bT D M) (r : ℂ) := by
  have hb := detects_nonzero hd
  obtain ⟨c, hc, hu⟩ := hd
  have he := s.coefficient_real D M hc hb
  exact ⟨c.re, by dsimp only; rwa [he], fun r hr => Complex.ofReal_injective ((hu _ hr).trans he.symm)⟩

end StressTensor.IsingIII.FieldIdentity
