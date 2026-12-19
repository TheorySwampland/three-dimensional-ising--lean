module

public import StressTensor.IsingIII.RadialSpin.Odd.Charge.Parity
public import StressTensor.IsingIII.RadialSpin.Odd.Charge.State
import StressTensor.IsingIII.RadialSpin.Odd.Bind.Action

/-! An even current acting on the magnetic vector produces an odd
reading. Together with the odd-current identity this treats either
spin parity without changing the magnetic normalization. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open MeasureTheory UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)
    {J : Field μ} {u x : Space μ} {f : Ambient μ → ℝ}

theorem Records.spin_neg (hx : Records x f) (hf : ∀ G, f (spinLp hμ G) = -f G) :
    spin hμ x = -x := by
  apply ext_inner_right ℝ
  intro y
  rw [← (spin hμ).inner_map_map (spin hμ x) y, spin_twice, inner_neg_left, hx.inner, hx.inner,
    spin_val, hf]

theorem moment_spin_neg (hJ : ∀ i j, Mode hs d (J i j))
    (he : ∀ i j, UniqueCFT.Radial.Even hμ (J i j)) (hu : spin hμ u = -u)
    (s r : ℝ) (χ : RealTest) (G : Ambient μ) (w : Point 2 → ℝ) (j : Fin 3) :
    moment hμ hs d J s χ (insertAt hμ hs Δ u 0 r) (spinLp hμ G) w j =
      -moment hμ hs d J s χ (insertAt hμ hs Δ u 0 r) G w j := by
  have hn : spinLp hμ (insertAt hμ hs Δ u 0 r) = -insertAt hμ hs Δ u 0 r := by
    rw [insert_spin, hu, insertAt, insertAt, Submodule.coe_neg, map_neg, smul_neg]
  unfold moment
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_neg]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have hb := insert_bounded hμ hs (hJ i j) z s
  have h := bind_insert_spin hμ hs (hJ i j) z s (insertAt hμ hs Δ u 0 r) (spinLp hμ G)
  rw [show spin hμ (J i j) = J i j from he i j, hn, spinLp_twice, bind_neg_middle hb] at h
  dsimp only
  rw [← h, neg_mul]

theorem rotation_spin_neg (hJ : ∀ i j, Mode hs d (J i j))
    (he : ∀ i j, UniqueCFT.Radial.Even hμ (J i j)) (hu : spin hμ u = -u)
    (s r : ℝ) (χ : RealTest) (G : Ambient μ) (i j : Fin 3) :
    Odd.rotation hμ hs d J s χ (insertAt hμ hs Δ u 0 r) (spinLp hμ G) i j =
      -Odd.rotation hμ hs d J s χ (insertAt hμ hs Δ u 0 r) G i j := by
  simp only [Odd.rotation, moment_spin_neg hμ hs hJ he hu, neg_sub, neg_sub_neg]

end StressTensor.IsingIII.RadialSpin.Odd
end
