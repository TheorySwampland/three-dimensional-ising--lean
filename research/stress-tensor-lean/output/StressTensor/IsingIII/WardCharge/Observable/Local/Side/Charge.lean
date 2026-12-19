module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Side.Main
public import StressTensor.IsingIII.WardCharge.Observable.Local.Slab.Main
public import StressTensor.IsingIII.WardCharge.Observable.Local.Flux.Main
import StressTensor.IsingIII.WardCharge.Surface.Boundary
import Mathlib.Tactic.Ring

/-! From the two orders of a current in real time to a Euclidean
charge. The first Wick phase is −i in the time component. The spatial
derivative of the cutoff enters with a minus sign in the holomorphic
derivative, and hence with a plus sign in the Euclidean reading. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ComplexConjugate
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place)
open Complex (I)
open scoped SchwartzMap

namespace Side

variable {F G : ℂ → ℂ} {R a : ℝ} {h : ℝ → ℝ} {η : 𝓢(Place, ℝ)}
    {χ : RealTest} {J : Flux.Current} {P : Set (Point 2)}

/-- The order with the current on the left has negative imaginary time. -/
def crossing (F : ℂ → ℂ) (h : ℝ → ℝ) (ε : ℝ) : ℂ :=
  I * ∫ t : ℝ, h t • (F ((t : ℂ) - ε * I) - F ((t : ℂ) + ε * I))

/-- The time slice through the anchor is never sampled by the Wick
identities. A value chosen there has no effect on the side integral. -/
theorem wick_jump (hG : Regular G R)
    (hd : ∀ z : ℂ, ‖z‖ < R → z.im ≠ 0 → HasDerivAt F (G z) z)
    (ha : 0 < a) (har : a < R / 4)
    (hc : Continuous h) (hs : HasCompactSupport h)
    (hw : ∀ t ∈ tsupport h, |t| < R / 4) (hu : (∫ t, h t) = 1)
    (hf : ∀ t : ℝ, |t| = a → F (t * I) = -I * Slab.face J η t)
    (hg : ∀ t : ℝ, |t| ≤ a → t ≠ 0 → G (t * I) = -Slab.side J η t) :
    Tendsto (crossing F h) (𝓝[>] 0)
      (𝓝 (Slab.face J η (-a) - Slab.face J η a + ∫ t in -a..a, Slab.side J η t)) := by
  have hs' : (∫ t : ℝ in -a..a, G (t * I)) = -(∫ t in -a..a, Slab.side J η t) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr_ae
    have hn : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by simp [ae_iff]
    filter_upwards [hn] with t ht ht'
    rw [Set.uIoc_of_le (neg_le_self ha.le)] at ht'
    exact hg t (abs_le.mpr ⟨ht'.1.le,ht'.2⟩) ht
  have hlim := (jump hG hd ha har hc hs hw hu).2
  rw [← Complex.ofReal_neg, hf (-a) (by rw [abs_neg, abs_of_pos ha]),
    hf a (abs_of_pos ha), hs', sub_neg_eq_add, mul_sub, ← mul_assoc, ← mul_assoc,
    mul_neg, Complex.I_mul_I, neg_neg, one_mul, one_mul] at hlim
  exact hlim

/-- The weak jump equals the smoothed charge on any window confined
to the time slab and equal to one near the anchor. -/
theorem jump_charge (hG : Regular G R)
    (hd : ∀ z : ℂ, ‖z‖ < R → z.im ≠ 0 → HasDerivAt F (G z) z)
    (ha : 0 < a) (har : a < R / 4)
    (hc : Continuous h) (hs : HasCompactSupport h)
    (hw : ∀ t ∈ tsupport h, |t| < R / 4) (hu : (∫ t, h t) = 1)
    (hf : ∀ t : ℝ, |t| = a → F (t * I) = -I * Slab.face J η t)
    (hg : ∀ t : ℝ, |t| ≤ a → t ≠ 0 → G (t * I) = -Slab.side J η t)
    (hJ : Flux.regular P J) (hP : ∀ p ∈ P, |p 0| ≤ a → p = 0)
    (hη : HasCompactSupport ⇑η) (hη₀ : (η : Place → ℝ) =ᶠ[𝓝 0] fun _ => 1)
    (hχ : HasCompactSupport ⇑χ) (hχ₀ : (χ : Point 2 → ℝ) =ᶠ[𝓝 0] fun _ => 1)
    (hχa : ∀ p ∈ tsupport ⇑χ, |p 0| < a) :
    Tendsto (crossing F h) (𝓝[>] 0) (𝓝 (Flux.charge J χ)) := by
  rw [Slab.charge_eq ha hJ hP hη hη₀ hχ hχ₀ hχa]
  exact wick_jump hG hd ha har hc hs hw hu hf hg

/-- In relative coordinates the marked point is at the origin. All
other slots may be on either side of the slab. -/
theorem jump_slot {m : ℕ} {x : Config 2 m} (i : Fin m)
    (hx : Function.Injective x) (hi : x i = 0)
    (hG : Regular G R) (hd : ∀ z : ℂ, ‖z‖ < R → z.im ≠ 0 → HasDerivAt F (G z) z)
    (ha : 0 < a) (har : a < R / 4)
    (hc : Continuous h) (hs : HasCompactSupport h)
    (hw : ∀ t ∈ tsupport h, |t| < R / 4) (hu : (∫ t, h t) = 1)
    (hf : ∀ t : ℝ, |t| = a → F (t * I) = -I * Slab.face J η t)
    (hg : ∀ t : ℝ, |t| ≤ a → t ≠ 0 → G (t * I) = -Slab.side J η t)
    (hJ : Flux.regular (Set.range x) J) (hgap : ∀ j, j ≠ i → a < |x j 0|)
    (hη : HasCompactSupport ⇑η) (hη₀ : (η : Place → ℝ) =ᶠ[𝓝 0] fun _ => 1) :
    Tendsto (crossing F h) (𝓝[>] 0) (𝓝 (Flux.slotCharge J x i)) := by
  have ho : IsOpen {p : Point 2 | |p 0| < a} :=
    isOpen_lt (continuous_apply _).abs continuous_const
  obtain ⟨χ,hχ,hsub,hχ₀⟩ := Surface.compact_plateau (K := {(0 : Point 2)})
    isCompact_singleton ho (Set.singleton_subset_iff.mpr (by simpa using ha))
  have he (j : Fin m) : (χ : Point 2 → ℝ) =ᶠ[𝓝 (x j)] fun _ => if i = j then 1 else 0 := by
    by_cases h : i = j
    · subst j
      rw [hi]
      simpa only [ite_true] using hχ₀ 0 rfl
    simp only [ite_eq_right h]
    exact notMem_tsupport_iff_eventuallyEq.mp fun hj =>
      (hgap j (Ne.symm h)).not_ge (le_of_lt (hsub hj))
  rw [Flux.slot_eq hJ hx i hχ he]
  refine jump_charge hG hd ha har hc hs hw hu hf hg hJ ?_ hη hη₀ hχ (hχ₀ 0 rfl)
    (fun _ hp => hsub hp)
  rintro _ ⟨j,rfl⟩ hj
  exact (congrArg x (by_contra fun hn => (hgap j hn).not_ge hj : j = i)).trans hi

end Side
end StressTensor.IsingIII.WardCharge.Observable.Local
end
