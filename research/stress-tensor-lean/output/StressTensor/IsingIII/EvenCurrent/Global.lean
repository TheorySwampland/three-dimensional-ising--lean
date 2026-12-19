module

public import StressTensor.IsingIII.EvenCurrent.Charge
public import StressTensor.IsingIII.EvenCurrent.Equation
public import StressTensor.IsingIII.EvenCurrent.Detection.Main
import StressTensor.IsingIII.RadialSpin.Identification
import StressTensor.IsingIII.Collision.Main
import StressTensor.Shear.Matrix.Single

/-! Global higher translation identity and its obstruction.
A nonzero coefficient would annihilate all separated moments of the
physical magnetic field in every complex null direction. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenCurrent

open UniqueCFT.Radial QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.RadialSpin.Odd
open scoped RealInnerProductSpace
open StressTensor.IsingIII.RadialSpin

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)
    {n : ℕ} {J : Rank.Index (n+2) → Space (Probe.law η p)} {χ : RealTest}

local notation "limitLaw" => IsFullScalingLimit.isSubsequentialScalingLimit (Probe.full h p) ha
local notation "scaleLaw" => Probe.scale h p

/-- One kernel, chosen independently of the number and positions of the
magnetic points, satisfies the global differential equation. -/
theorem global_identity {Q : Rank.Index (n+1) → Space (Probe.law η p)}
    (hJ : ∀ w, Odd.Conserved limitLaw scaleLaw ((n:ℝ)+3) (Rank.slice J w))
    (hχ : Odd.Cutoff χ) (hm : ∀ v, Mode scaleLaw (Δ + ((n+1:ℕ):ℝ)) (Q v))
    (hrec : ∀ {s : ℝ}, 0 < s → s ≤ 1/1024 → ∀ v,
      Records (Q v) (fun G => Rank.constantFlux limitLaw scaleLaw ((n:ℝ)+3)
        J s χ (magnet h p) G v))
    {c : ℝ} (hc : c ≠ 0)
    (hp : ∀ w : Fin 3 → ℂ, (∑ i, w i * w i) = 0 → ∀ F,
      polar Q w F = (c : ℂ) * polar (word limitLaw scaleLaw Δ (magnet h p) (n+1)) w F) :
    ∃ K : CorrelationKernel, RepresentsSeparatedMoments η K ∧ IsingIII.Collision.Vanishes (n+1) K := by
  obtain ⟨W, _, _, hw, _, _, _, T, _, _, hT, hK⟩ := exists_realized_multiplet h p ha
  refine ⟨magneticKernel T.kernel, hT.magnetic, ?_⟩
  intro k x hsep w hnull
  obtain ⟨s, B, H, hs, hb, hgap, hH, he, hsum⟩ :=
    charge_sum limitLaw (Probe.conformal h p) hsep hJ hχ (magnet_facts h p ha).2.2.1 hm hrec
  let e := Δ + ((n+1:ℕ):ℝ)
  let F (i : Fin k) := (s^e)⁻¹ • Shear.Element.read limitLaw scaleLaw (x i) s (H i)
  have hF (i) (y) : F i y = ⟪insertAt limitLaw scaleLaw e y (x i) s, H i⟫ := by
    simp only [F, smul_apply, smul_eq_mul, Shear.Element.read_apply,
      insertAt, real_inner_smul_left]
  refine polar_sum w (pow_ne_zero k (inv_ne_zero (Probe.probeScale_pos h p).ne')) hc
    F (hp w hnull) ?_ ?_
  · intro v
    simp only [hF]
    exact hsum v
  intro i v
  rw [hF]
  exact magnetic_word h p ha hw hK hT.magnetic hsep hs hb hgap i (hH i) (he i) _ v

/-- A higher current has zero constant charge on the magnetic point.
The charge representation is tested on its highest polarization. -/
theorem constant_charge_zero (hn : 1 ≤ n) (hsym : Rank.Symmetric J) (ht : Rank.Tracefree J)
    (hc : Rank.Covariant limitLaw J)
    (hp : ∀ v, UniqueCFT.Radial.Primary limitLaw scaleLaw ((n:ℝ)+3) (J v))
    (hχ : Odd.Cutoff χ) {s : ℝ} (hs : 0 < s) (hb : s ≤ 1/1024)
    (G : Ambient (Probe.law η p)) (hG : G ∈ localSpace (Probe.law η p) (outside 1))
    (v : Rank.Index (n+1)) :
    Rank.constantFlux limitLaw scaleLaw ((n:ℝ)+3) J s χ (magnet h p) G v = 0 := by
  have hcf := Probe.conformal h p
  obtain ⟨hsign, href, hu, _⟩ := magnet_facts h p ha
  obtain ⟨Q, hrec, hS, hT, hC, hm, _⟩ :=
    Rank.constant_states limitLaw hcf hsym ht hc hp hu hsign href
  simp only [← Nat.cast_succ] at hm
  obtain ⟨c, he⟩ := magnetic_coefficient h p ha hC hm
  have hz : c = 0 := by
    by_contra hne
    obtain ⟨K, hK, hv⟩ := global_identity h p ha
      (Rank.slice_conserved limitLaw hcf hsym ht hc hp) hχ hm (hrec hχ) hne he
    exact IsingIII.Collision.not_vanishes h hK (show 2 ≤ n+1 by omega) hv
  have hnull : (∑ i, (![1, -Complex.I, 0] : Fin 3 → ℂ) i *
      (![1, -Complex.I, 0] : Fin 3 → ℂ) i) = 0 := by
    simp [Fin.sum_univ_three]
  have hq := zero_of_polar limitLaw (Nat.succ_pos n) hS hT hC (fun F => by
    rw [he _ hnull F, hz, Complex.ofReal_zero, zero_mul])
  exact (hrec hχ hs hb v).zero (by rw [hq]; rfl) hG

end StressTensor.IsingIII.EvenCurrent
end
