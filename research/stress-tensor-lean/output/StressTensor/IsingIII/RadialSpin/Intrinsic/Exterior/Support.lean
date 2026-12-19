module

public import StressTensor.IsingIII.RadialSpin.Intrinsic.Exterior.Basic
import StressTensor.Shear.Detect.Vanishing
import StressTensor.Cone.Mass
import Mathlib.Tactic.Linarith

/-! Common support bounds for unrelated positive windows pinching
the points of a finite exterior configuration. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open Filter MeasureTheory UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open scoped Topology RealInnerProductSpace

variable {n : ℕ} {Y : Config 2 n} {f : Fin n → ℕ → RealTest}

/-- One positive radius works for the whole tail of the window family. -/
theorem exterior_window_support (hi : Function.Injective Y) (hy : ∀ i, 1 < radius (Y i))
    (hf : ∀ i, Joint.Pinches (Y i) (f i)) :
    ∃ s : ℝ, 0 < s ∧ (∀ i, 1 + s ≤ radius (Y i)) ∧
      (∀ i j, i ≠ j → 2 * s ≤ radius (Y i - Y j)) ∧
      ∀ᶠ k in atTop, (∀ i, HasCompactSupport ⇑(f i k)) ∧
        Color.Spaced (fun i => f i k) s ∧
        ∀ i, ∀ z ∈ tsupport ⇑(f i k), 1 + s ≤ radius z := by
  obtain ⟨r, hr, ho, hd⟩ := (exterior_small hi hy).exists
  have hopen (i : Fin n) : IsOpen (insideAt (Y i) (r/2)) := by
    apply isOpen_lt _ continuous_const
    unfold radius
    fun_prop
  have hs : ∀ᶠ k in atTop, ∀ i, HasCompactSupport ⇑(f i k) ∧
      tsupport ⇑(f i k) ⊆ insideAt (Y i) (r/2) :=
    eventually_all.mpr fun i =>
      Shear.Detect.eventually_supported (hf i) (hopen i) (insideAt_center _ (half_pos hr))
  refine ⟨r/2, half_pos hr, fun i => by linarith only [ho i, hr],
    fun i j hij => by linarith only [hd i j hij, hr], ?_⟩
  filter_upwards [hs] with k hk
  have hb (i : Fin n) (z : Point 2) (hz : z ∈ tsupport ⇑(f i k)) :
      radius (z - Y i) < r/2 := (hk i).2 hz
  refine ⟨fun i => (hk i).1, ?_, ?_⟩
  · intro i j hij z hz w hw
    have ht := radius_triangle (Y i) z (Y j)
    rw [radius_sub (Y i) z] at ht
    linarith only [ht, radius_triangle z w (Y j), hb i z hz, hb j w hw, hd i j hij]
  intro i z hz
  have ht := radius_triangle (Y i) z 0
  rw [sub_zero, sub_zero, radius_sub (Y i) z] at ht
  linarith only [ht, hb i z hz, ho i]

theorem exterior_window_near (hf : ∀ i, Joint.Pinches (Y i) (f i))
    {U : Set (Config 2 n)} (hU : U ∈ 𝓝 Y) :
    ∀ᶠ k in atTop, ∀ y, UniqueCFT.productWeight (fun i => f i k) y ≠ 0 → y ∈ U := by
  obtain ⟨δ, hδ, hd⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  filter_upwards [eventually_all.mpr (fun i => hf i δ hδ)] with k hk y hy
  apply hd
  refine Metric.mem_closedBall.mpr ((dist_pi_le_iff hδ.le).mpr fun i => ?_)
  exact Metric.mem_closedBall.mp ((hk i).support
    (Finset.prod_ne_zero_iff.mp hy i (Finset.mem_univ i)))

/-- Uniformity in a Hilbert test allows the test to depend on the window. -/
theorem exterior_average_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hf : ∀ i, Joint.Pinches (Y i) (f i)) {B : Config 2 n → E} (hB : Continuous B)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ X : E,
      Integrable (fun y => UniqueCFT.productWeight (fun i => f i k) y * ⟪B y, X⟫) volume →
      |(∫ y, UniqueCFT.productWeight (fun i => f i k) y * ⟪B y, X⟫) - ⟪B Y, X⟫| ≤ ε * ‖X‖ := by
  have hd : {y | dist (B y) (B Y) < ε} ∈ 𝓝 Y :=
    Metric.tendsto_nhds.mp (hB.tendsto Y) ε hε
  filter_upwards [exterior_window_near hf hd, eventually_all.mpr (fun i => hf i 1 one_pos)]
    with k hk hu X hi
  refine Cone.mass_estimate (w := UniqueCFT.productWeight (fun i => f i k))
    (fun _ => Finset.prod_nonneg fun i _ => (hu i).nonneg _)
    (Cone.prod_mass fun i => (hu i).mass) hi ?_
  intro y hy
  have hb : dist (B y) (B Y) < ε := hk y hy
  rw [dist_eq_norm] at hb
  rw [← inner_sub_left]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hb.le (norm_nonneg _))

end StressTensor.IsingIII.RadialSpin.Intrinsic
end
