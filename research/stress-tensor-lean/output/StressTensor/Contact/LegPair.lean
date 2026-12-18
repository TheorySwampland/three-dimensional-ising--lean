module

public import StressTensor.Contact.NoiseLevel
import Mathlib.Tactic.Ring

/-! A single close noise detector. Freeze the test at the center,
use its exact trace cancellation, then pay for the difference by one
derivative of the magnetic test. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D UniqueCFT.Mixing
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Ward (Covers noiseLeg noiseLeg_shift constantLeg
  meshWeight noiseLeg_sub noiseLeg_local constantLeg_cancel)
open StressTensor.Affine (domain)
open StressTensor.Agreement (translatedWeight outerSize FiniteSpin)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {s m : ℕ} {x : Site} {D : Finset Site} {o : Origin ν}
    {H : Point 2 → Tensor} {f : Fin m → RealTest} {A T : Tensor}
    {C M a B J R L : ℝ} {c : Control ν ℓ m R J}

theorem noise_integral (ν : CriticalState) (s : ℕ) (M : ℝ) (x : Site)
    (A : Tensor) (w : Site → ℝ) {G : Observable} (hg : FiniteSpin G) :
    (∫ σ, noiseLeg ν (translate x (domain s M)) s x A w σ * G σ ∂ν.val.toMeasure) =
      (∫ σ, shiftReading x (constantLeg ν s M A (w x)) σ * G σ ∂ν.val.toMeasure) +
      (∫ σ, noiseLeg ν (translate x (domain s M)) s x A (weightError x w) σ *
        G σ ∂ν.val.toMeasure) := by
  let E := translate x (domain s M)
  have hi (v : Site → ℝ) :
      Integrable (fun σ => noiseLeg ν E s x A v σ * G σ) ν.val.toMeasure :=
    (FiniteSpin.mul ⟨_,noiseLeg_local ν E s x A v⟩ hg).integrable ν
  rw [← noiseLeg_shift,← integral_add (hi _) (hi _),weightError,noiseLeg_sub]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [Pi.sub_apply]
  unfold centeredWeight E
  ring

def Origin.legCost (o : Origin ν) (c : Control ν ℓ m R J) (b : ℝ) :=
  o.noiseCost c b + b * c.D * (o.attach c).product 1

theorem Origin.leg_nonneg (o : Origin ν) (c : Control ν ℓ m R J) (hB : 0 < B) :
    0 ≤ o.legCost c B := add_nonneg (o.noise_nonneg c hB)
      (mul_nonneg (mul_pos hB c.Dpos).le ((o.attach c).product_pos 1).le)

theorem actual_noise_pair
    (p : Sample (o.attach c) a (z a : ℝ) (outerSize L a) (translatedWeight z f a x) T)
    (hw : TestBound H f L J) (hx : x ∈ physicalBox L a) (hd : Covers D a f)
    (hB : 0 < B) (hC : 0 < C) (hc : DetectorBound ν C)
    (hs : Odd s) (hM : 1 ≤ M) (hu : a * enclosure s M ≤ 1)
    (ht : A.trace = 0) (hj : JointBound ν s M x A B)
    (i : Fin m) (I : Finset (Fin m)) :
    |∫ σ, noiseLeg ν (translate x (domain s M)) s x A (meshWeight z a (f i)) σ *
      farProduct z a f D x (enclosure s M) I σ ∂ν.val.toMeasure| ≤
      o.legCost c (B*C*J) * a^3 * ((enclosure s M:ℝ)^3 * (a * enclosure s M)^o.exponent) := by
  let t := enclosure s M
  have ha := p.packet.mesh
  have hJ := zero_lt_one.trans_le hw.constant
  have hp : 0 < t := enclosure_pos s M
  have hloc : SpinLocal (box t) (constantLeg ν s M A (meshWeight z a (f i) x)) :=
    (noiseLeg_local ν (domain s M) s 0 A _).mono (domain_subset _ _)
  have hcancel := constantLeg_cancel ν hs M A (meshWeight z a (f i) x) o ht
  have h₁ := noise_pair p hloc hcancel (by positivity : 0 < B*C*J)
    (hj.freeze hc hs.pos hM p.packet i) hp hu I
  rw [← translated_pair ν z ha hw hx hd hloc I] at h₁
  have hg := p.far_product hw hx hd t I
  have h₂ := (hj.error hc hs.pos hM p.packet i).pair hg
  rw [noise_integral ν s M x A _ hg.support,Origin.legCost,add_mul,add_mul]
  refine (abs_add_le _ _).trans (add_le_add h₁ (h₂.trans ?_))
  have hvar := p.growth.variation hp hu (show o.exponent ≤ 1/4 from min_le_right ..)
  have hpos := (o.attach c).product_pos 1
  change B*C*J * amplitude ν a (z a : ℝ) t * (a*t) * (o.attach c).product 1 ≤ _
  calc
    _ = B*C*J * (o.attach c).product 1 * a^3 * (t:ℝ)^3 *
        (a*t*((z a:ℝ) * UniqueCFT.Report.Response.arm ν t)) := by unfold amplitude; ring
    _ ≤ B*C*J * (o.attach c).product 1 * a^3 * (t:ℝ)^3 * (c.D * (a*t)^o.exponent) :=
      mul_le_mul_of_nonneg_left hvar (by positivity)
    _ = _ := by unfold t; ring

end StressTensor.Contact
end
