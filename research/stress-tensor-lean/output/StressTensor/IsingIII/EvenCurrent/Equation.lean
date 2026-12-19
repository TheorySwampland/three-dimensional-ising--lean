module

public import StressTensor.IsingIII.EvenCurrent.Polar
public import StressTensor.IsingIII.EvenCurrent.Derivative.Main
public import StressTensor.IsingIII.Collision.Basic
public import StressTensor.IsingIII.RadialSpin.Odd.Reading.Main
import StressTensor.IsingIII.WardCharge.Parts

/-! Identify the sum over all marked points with the higher translation
operator on separated magnetic moments. The normalization of the physical
magnetic field is independent of the position being differentiated. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenCurrent

open UniqueCFT.Radial QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.RadialSpin.Odd
open scoped RealInnerProductSpace
open Filter MeasureTheory
open scoped Topology

section

variable {μ : FieldLaw} {k m : ℕ} {K : CorrelationKernel} {x : Config 2 k}

/-- An ordinary real functional suffices at each marked magnetic point. -/
theorem polar_sum (z : Fin 3 → ℂ) {Q D : Rank.Index m → Space μ}
    {b c : ℝ} (hb : b ≠ 0) (hc : c ≠ 0) (F : Fin k → Space μ →L[ℝ] ℝ)
    (hp : ∀ L, polar Q z L = (c : ℂ) * polar D z L)
    (hs : ∀ v, (∑ i, F i (Q v)) = 0)
    (hd : ∀ i v, F i (D v) = b * iteratedFDeriv ℝ m (K k) x
      (fun j => Pi.single i (Pi.single (v j) 1))) :
    (∑ i, IsingIII.Collision.D_m m K x i z) = 0 := by
  have hz : (∑ i, polar Q z (F i)) = 0 := by
    unfold polar
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ← Complex.ofReal_sum, hs, Complex.ofReal_zero, mul_zero,
      Finset.sum_const_zero]
  have he (i) : polar D z (F i) = (b : ℂ) * IsingIII.Collision.D_m m K x i z := by
    rw [polar, IsingIII.Collision.D_m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hd, Complex.ofReal_mul, mul_left_comm]
  simp only [hp, he, ← Finset.mul_sum] at hz
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (Complex.ofReal_ne_zero.mpr hc))).resolve_left
    (Complex.ofReal_ne_zero.mpr hb)

private theorem spacing_near {s : ℝ} (hs : ∀ i j, i ≠ j → 4*(s+s) < radius (x i - x j))
    (j : Fin k) :
    ∀ᶠ y in 𝓝 (x j), ∀ i l, i ≠ l →
      4*(s+s) < radius (Function.update x j y i - Function.update x j y l) := by
  have hu : Continuous (fun y => Function.update x j y) := continuous_const.update j continuous_id
  refine eventually_all.mpr fun i => eventually_all.mpr fun l => ?_
  by_cases he : i = l
  · exact .of_forall fun _ h => (h he).elim
  have hcont : Continuous (fun y =>
      radius (Function.update x j y i - Function.update x j y l)) := by
    have hr : Continuous (radius : Point 2 → ℝ) := by unfold radius; fun_prop
    exact hr.comp (((continuous_apply i).comp hu).sub ((continuous_apply l).comp hu))
  exact ((hcont.tendsto (x j)).eventually_const_lt
    (by simpa only [Function.update_eq_self] using hs i l he)).mono fun _ hy _ => hy

end

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)

local notation "limitLaw" => IsFullScalingLimit.isSubsequentialScalingLimit (Probe.full h p) ha
local notation "scaleLaw" => Probe.scale h p

/-- Exact word readings in physical magnetic units at every derivative order. -/
theorem magnetic_word {W : Tensor →ₗ[ℝ] Space (Probe.law η p)} {K : MixedKernel}
    (hc : Joint.Coherent (RadialSpin.data h p ha W))
    (hK : Joint.Represents (RadialSpin.data h p ha W) K)
    (hr : RepresentsSeparatedMoments η (magneticKernel K))
    {k : ℕ} {x : Config 2 k} (hx : Function.Injective x) {s B : ℝ}
    (hs : 0 < s) (hb : s < B) (hsep : ∀ i j, i ≠ j → 4*(s+s) < radius (x i - x j))
    (i : Fin k) {H : Ambient (Probe.law η p)}
    (hH : H ∈ localSpace (Probe.law η p) (outsideAt (x i) B))
    (he : ∀ y, ⟪insertAt limitLaw scaleLaw Δ (magnet h p) y s, H⟫ =
      ∫ ω, ∏ j, insertAt limitLaw scaleLaw Δ (magnet h p) ((Function.update x i y) j) s ω
        ∂(Probe.law η p).toMeasure)
    (m : ℕ) (v : Rank.Index m) :
    ⟪insertAt limitLaw scaleLaw (Δ + (m:ℝ)) (word limitLaw scaleLaw Δ (magnet h p) m v)
      (x i) s, H⟫ =
      (Joint.probeScale η p)⁻¹ ^ k * iteratedFDeriv ℝ m (magneticKernel K k) x
        (fun j => Pi.single i (Pi.single (v j) 1)) := by
  refine word_read limitLaw (Probe.conformal h p) hs hb hH (magnet_facts h p ha).2.2.1
    (WardCharge.magnetic_smooth hr hx) ?_ m v
  filter_upwards [spacing_near hsep i] with y hy
  rw [he]
  exact magnet_moment h p ha hc hK (Function.update x i y) (fun _ => s) (fun _ => hs) hy

end StressTensor.IsingIII.EvenCurrent
end
