module

public import StressTensor.Contact.Detector
public import StressTensor.Mirror.Noise.Level
import Mathlib.Tactic.Ring

/-! Transfer the joint second-moment bound to two distinct spin readings.
Only the frozen one needs the signed estimate. The variation already
contains a full factor of the physical shell radius. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D UniqueCFT.Mixing
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Ward (Covers noise noiseLeg noiseLeg_level noiseLeg_shift constantLeg
  farWeight meshWeight far_reading)
open StressTensor.Affine (domain noisy)
open StressTensor.Agreement (translatedWeight translated_leg outerSize)
open UniqueCFT.Observation (L2Bound)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {s t m : ℕ} {x : Site} {F : Observable} {D : Finset Site}
    {H : Point 2 → Tensor} {f : Fin m → RealTest} {A T : Tensor}
    {C M a B J R L : ℝ} {c : Control ν ℓ m R J}

theorem Level.shift (h : Level ν F 1 B) (x : Site) : Level ν (shiftReading x F) 1 B := by
  obtain ⟨S,hS⟩ := h.support
  refine ⟨⟨_,hS.shift x⟩,h.nonneg,?_⟩
  simp only [pow_one,sq]
  exact (((hS.mul hS).integral_translate ν x).le.trans (by simpa only [sq] using h.square))

theorem Level.unshift (h : Level ν (shiftReading x F) 1 B) : Level ν F 1 B := by
  have he : shiftReading (-x) (shiftReading x F) = F := by
    funext σ
    simp only [shiftReading,add_assoc,add_neg_cancel,add_zero]
  simpa only [he] using h.shift (-x)

def JointBound (ν : CriticalState) (s : ℕ) (M : ℝ) (x : Site) (A : Tensor) (B : ℝ) : Prop :=
  let E := translate x (domain s M)
  L2Bound (ν.val.toMeasure.prod (noise E)) (fun p => noisy ν E s x A p.1 p.2) B

theorem JointBound.freeze (h : JointBound ν s M x A B) (hc : DetectorBound ν C)
    (hs : 0 < s) (hM : 1 ≤ M) (hp : Packet (translatedWeight z f a x) a (z a : ℝ) J)
    (i : Fin m) :
    Level ν (constantLeg ν s M A (meshWeight z a (f i) x)) 1
      (B * C * J * amplitude ν a (z a : ℝ) (enclosure s M)) := by
  unfold JointBound at h
  have he := noiseLeg_level h (centeredWeight x (meshWeight z a (f i)))
  unfold centeredWeight at he
  rw [noiseLeg_shift] at he
  refine he.unshift.mono ?_
  exact (mul_le_mul_of_nonneg_left (hc.freeze hs hM hp i) h.nonneg).trans_eq (by ring)

theorem JointBound.error (h : JointBound ν s M x A B) (hc : DetectorBound ν C)
    (hs : 0 < s) (hM : 1 ≤ M) (hp : Packet (translatedWeight z f a x) a (z a : ℝ) J)
    (i : Fin m) :
    Level ν (noiseLeg ν (translate x (domain s M)) s x A (weightError x (meshWeight z a (f i)))) 1
      (B * C * J * amplitude ν a (z a : ℝ) (enclosure s M) * (a * enclosure s M)) := by
  unfold JointBound at h
  refine (noiseLeg_level h _).mono ?_
  exact (mul_le_mul_of_nonneg_left (hc.error hs hM hp i) h.nonneg).trans_eq (by ring)

def farProduct (z : ℝ → NormalizationFactor) (a : ℝ) (f : Fin m → RealTest)
    (D : Finset Site) (x : Site) (t : ℕ) (I : Finset (Fin m)) : Observable :=
  fun σ => ∏ j ∈ I, reading D (farWeight x t (meshWeight z a (f j))) σ

theorem far_product_eq (z : ℝ → NormalizationFactor)
    (ha : 0 < a) (hw : TestBound H f L J) (hx : x ∈ physicalBox L a)
    (hd : Covers D a f) (t : ℕ) (I : Finset (Fin m)) :
    farProduct z a f D x t I = shiftReading x
      (fun σ => ∏ j ∈ I, leg (translatedWeight z f a x j) t (outerSize L a) σ) := by
  funext σ
  simp only [farProduct,far_reading z hd,shiftReading,translated_leg z ha hw hx]

theorem Sample.far_product
    (p : Sample c a (z a : ℝ) (outerSize L a) (translatedWeight z f a x) T)
    (hw : TestBound H f L J) (hx : x ∈ physicalBox L a)
    (hd : Covers D a f) (t : ℕ) (I : Finset (Fin m)) :
    Level ν (farProduct z a f D x t I) 1 (c.product 1) := by
  rw [far_product_eq z p.packet.mesh hw hx hd]
  have hg : Between (translatedWeight z f a x) (outerSize L a) t t
      (fun i => leg (translatedWeight z f a x i) t (outerSize L a)) :=
    fun _ => ⟨t,le_rfl,le_rfl,rfl⟩
  exact (p.product_bound hg I (by decide : 0 < 1) (by decide)).shift x

end StressTensor.Contact
end
