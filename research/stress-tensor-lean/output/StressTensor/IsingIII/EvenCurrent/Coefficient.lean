module

public import StressTensor.IsingIII.EvenCurrent.Polar
public import StressTensor.IsingIII.EvenCurrent.Frequency.Main
public import StressTensor.IsingIII.EvenCurrent.Level
public import StressTensor.IsingIII.EvenCurrent.Transport.Main
import Mathlib.Tactic.Ring

/-! The extremal angular Fourier coefficient is a fixed null polarization.
The radial level decomposition at one Cartesian entry therefore suffices
to identify the entire highest angular response. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenCurrent

open UniqueCFT.Radial QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.RadialSpin.Odd
open scoped RealInnerProductSpace
open StressTensor.Separation

section

variable {m : ℕ} {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Q D : Rank.Index m → Space μ} (hμ : IsSubsequentialScalingLimit ν p a μ)

/-- Fourier coefficient of a sphere reading at physical frequency m. -/
def highest (m : ℕ) (F : Space μ →L[ℝ] ℝ) : Space μ →ₗ[ℝ] ℂ where
  toFun x := extract m (fun t => (F (turn hμ 0 1 (t/2) x) : ℂ))
  map_add' := by
    intro x y
    simp only [map_add, Complex.ofReal_add]
    exact (extract (m:ℤ)).map_add _ _
  map_smul' := by
    intro c x
    simp only [map_smul, smul_eq_mul, Complex.ofReal_mul, extract_const_mul,
      RingHom.id_apply, Complex.real_smul]

theorem highest_eq (hc : Rank.Covariant hμ Q) (F : Space μ →L[ℝ] ℝ) (v : Rank.Index m) :
    highest hμ m F (Q v) = (1/2 : ℂ)^m * (∏ i, (![1, Complex.I, 0] : Fin 3 → ℂ) (v i)) *
      polar Q ![1, -Complex.I, 0] F := by
  change extract m (fun t => (F (turn hμ 0 1 (t/2) (Q v)) : ℂ)) = _
  simp only [hc 0 1 (by decide), Rank.rotate, map_sum, map_smul, smul_eq_mul, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_prod]
  rw [extract_sum m _ (fun w t =>
    (∏ i, (planeTurn 0 1 (t/2) (axis (v i)) (w i) : ℂ)) * (F (Q w) : ℂ)), polar, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [extract_mul_const, extract_axes, mul_assoc]

theorem highest_low {x : Space μ} (hx : x ∈ angularSpace hμ (m:ℝ))
    (F : Space μ →L[ℝ] ℝ) : highest hμ m F x = 0 :=
  (hx F).extract_zero (j := m) (by rw [Int.cast_natCast]; exact le_abs_self _)

private theorem common_coefficient (hc : Rank.Covariant hμ Q) (hd : Rank.Covariant hμ D)
    {y : Space μ} {c : Rank.Index m → ℝ} (hy : y ∈ angularSpace hμ (m:ℝ))
    (he : Q (fun _ => 0) = y + ∑ v, c v • D v) :
    ∃ r : ℝ, ∀ z : Fin 3 → ℂ, (∑ i, z i * z i) = 0 → ∀ F : Space μ →L[ℝ] ℝ,
      polar Q z F = (r : ℂ) * polar D z F := by
  let b : ℂ := ∑ v, (c v : ℂ) * ∏ i, (![1, Complex.I, 0] : Fin 3 → ℂ) (v i)
  refine ⟨b.re, polar_real hμ hc hd (c := b) ?_⟩
  intro F
  have h := congrArg (highest hμ m F) he
  rw [map_add, highest_low hμ hy, zero_add, map_sum, highest_eq hμ hc,
    show (∏ _i : Fin m, (![1, Complex.I, 0] : Fin 3 → ℂ) 0) = 1 by simp, mul_one] at h
  apply mul_left_cancel₀ (pow_ne_zero m (by norm_num : (1/2 : ℂ) ≠ 0))
  rw [h, show b = _ from rfl, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_smul, highest_eq hμ hd, Complex.real_smul]
  ring

end

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)

/-- The same real number works for every exterior reading and every
complex null vector, without specifying the action of a reflection on Q. -/
theorem magnetic_coefficient {m : ℕ} {Q : Rank.Index m → Space (Probe.law η p)}
    (hc : Rank.Covariant ((Probe.full h p).isSubsequentialScalingLimit ha) Q)
    (hm : ∀ v, Mode (Probe.scale h p) (Δ + (m:ℝ)) (Q v)) :
    ∃ c : ℝ, ∀ z : Fin 3 → ℂ, (∑ i, z i * z i) = 0 →
      ∀ F : Space (Probe.law η p) →L[ℝ] ℝ,
      polar Q z F = (c : ℂ) * polar
        (word ((Probe.full h p).isSubsequentialScalingLimit ha) (Probe.scale h p)
          Δ (magnet h p) m) z F := by
  have hμ := (Probe.full h p).isSubsequentialScalingLimit ha
  obtain ⟨_, hv, hu, _⟩ := magnet_facts h p ha
  obtain ⟨y, c, hy, he⟩ := magnetic_level h p ha m (hm (fun _ => 0))
  exact common_coefficient hμ hc (word_covariant hμ (Probe.conformal h p) hu hv m) hy he

end StressTensor.IsingIII.EvenCurrent
end
