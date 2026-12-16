module

public import UniqueCFT.Conformal.Modular.Bisognano.Cone
public import UniqueCFT.Conformal.Modular.Bisognano.BoostPhase
public import UniqueCFT.Analysis.Modular.Bisognano.Rapid
public import UniqueCFT.Analysis.Modular.Bisognano.SchwartzBase

/-!
# Analytic frequency packets for wedge words

We retain the actual compact tensor support and a fixed smooth
neighborhood of the spectral cone. All jets are uniformly rapidly
decreasing on each compact subset of the closed boost strip.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Bisognano

open Complex MeasureTheory OSReconstruction GNS QFTInfra.Foundation
open scoped Real

open scoped SchwartzMap
open QFTInfra.Foundation.Minkowski

variable {n : ℕ} (u : WedgeWord n)

def flatSupport : Set (Flat (n * (2+1))) := (flattenCLEquivReal n (2+1)) '' patch u

def flatAmplitude : 𝓢(Flat (n * (2+1)),ℂ) :=
  _root_.flattenSchwartzNPoint (d := 2) u.product

theorem flatAmplitude_apply (x : Config 2 n) :
    flatAmplitude u (flattenCLEquivReal n (2+1) x) = u.product x := by
  rw [flatAmplitude, _root_.flattenSchwartzNPoint_apply, ContinuousLinearEquiv.symm_apply_apply]

theorem flat_amplitude : Amplitude (flatSupport u) (flatAmplitude u) := by
  have hk : IsCompact (flatSupport u) :=
    (patch_compact u).image (flattenCLEquivReal _ _).continuous
  refine ⟨hk,(flatAmplitude u).smooth _,closure_minimal ?_ hk.isClosed⟩
  intro x hx
  obtain ⟨y,rfl⟩ := (flattenCLEquivReal n (2+1)).surjective x
  rw [Function.mem_support, flatAmplitude_apply, WedgeWord.product_apply, ofReal_ne_zero] at hx
  refine ⟨y,?_,rfl⟩
  intro i hi
  exact subset_closure (show y i ∈ Function.support (u.f i : Point 2 → ℝ)
    from (Finset.prod_ne_zero_iff.mp hx) i (Finset.mem_univ _))

def frequencyCutoff (n : ℕ) : FixedConeCutoff (spectral n) :=
  dualConeCutoff ((flattenCLEquivReal n (2+1)) '' ForwardConeAbs 2 n)

theorem frequency_cutoff (n : ℕ) :
    Cutoff (thickening (spectral n)) (frequencyCutoff n).val :=
  ⟨(frequencyCutoff n).smooth,cutoff_support _,(frequencyCutoff n).deriv_bound⟩

def frequencyPacket (z : ℂ) (p : Flat (n * (2+1))) :=
  ((frequencyCutoff n).val p : ℂ) *
    (boostPhase n).transform (flatSupport u) (flatAmplitude u) z p

theorem frequency_packet : Packet (boostPhase n) (flatSupport u)
    (thickening (spectral n)) (frequencyPacket u) :=
  Packet.atom (frequency_cutoff n) (flat_amplitude u)

theorem frequency_rapid : RapidFamily (frequencyPacket u) Borchers.strip where
  smooth := (frequency_packet u).smooth
  hol := (frequency_packet u).jet_entire
  bound D hD hS := by
    refine (frequency_packet u).jet_bound
      (control_thickening hD (flat_amplitude u).compact (spectral_nonempty n) ?_)
    rintro z hz p hp _ ⟨x,hx,rfl⟩
    rw [boostPhase_angle]
    change (exponent z _ ((flattenCLEquivReal _ _).symm (flattenCLEquivReal _ _ x))).re ≤ 0
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact spectral_exponent u hx (hS hz) hp

theorem frequency_value (z : ℂ) {p} (hp : p ∈ spectral n) :
    frequencyPacket u z p = kernel u z (flatPoint p) := by
  rw [frequencyPacket, cutoff_value _ hp, ofReal_one, one_mul,
    Phase.transform_full _ (flat_amplitude u), integral_flatten_change_of_variables, kernel]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [flatAmplitude_apply, Phase.plane, boostPhase_angle, mul_comm]
  exact congrArg (u.product x * ·) (congrArg exp (congrArg (exponent z (flatPoint p))
    ((flattenCLEquivReal n (2+1)).symm_apply_apply x)))

/-- Inverse Fourier transformation of a flat frequency test. -/
def physicalTest (n : ℕ) : 𝓢(Flat (n * (2+1)),ℂ) →L[ℂ] Test 2 n :=
  (_root_.unflattenSchwartzNPoint (d := 2) (n := n)).comp physicsFourierFlatInvCLM

theorem physicalTest_fourier (f : 𝓢(Flat (n * (2+1)),ℂ)) :
    physicsFourierFlatCLM (_root_.flattenSchwartzNPoint (d := 2) (physicalTest n f)) = f := by
  have he : _root_.flattenSchwartzNPoint (d := 2) (physicalTest n f) =
      physicsFourierFlatInvCLM f := by
    apply SchwartzMap.ext
    intro x
    rw [physicalTest, ContinuousLinearMap.comp_apply, _root_.flattenSchwartzNPoint_apply,
      _root_.unflattenSchwartzNPoint_apply, ContinuousLinearEquiv.apply_symm_apply]
  rw [he,physicsFourierFlatCLM_inv_right]

/-- Pointwise identification on precisely the spectral support. -/
theorem physical_kernel {z : ℂ} (hz : z ∈ Borchers.strip) (p : Config 2 n)
    (hp : ∀ i, tailMomentum p i ∈ closedFutureCone 2) :
    (∫ x, physicalTest n ((frequency_rapid u).test z) x *
      Complex.exp (Complex.I * (↑(∑ i, ∑ j, p i j * x i j : ℝ) : ℂ))) = kernel u z p := by
  obtain ⟨q,rfl⟩ := (flattenCLEquivReal n (2+1)).symm.surjective p
  rw [← physicsFourier_integral _ q, physicalTest_fourier,
    RapidFamily.test_apply _ hz, frequency_value u z (dual_of_tailMomentum hp)]

end UniqueCFT.Modular.Bisognano
end
