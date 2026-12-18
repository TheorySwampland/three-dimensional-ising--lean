module

public import StressTensor.Contact.Noise
public import StressTensor.Ward.Scale
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Ring

/-! The near detector is split into its value at the stress center
and the first-order variation of the test. Its norm is taken on the
actual translated domain, even if the origin lies outside it. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open MeasureTheory QFTModel.Ising3D UniqueCFT.Mixing
open UniqueCFT.Report.Response (arm)
open StressTensor.Ward (detector detector_scale detector_sq meshWeight)
open StressTensor.Affine (strength domain)
open StressTensor.Agreement (translatedWeight)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {s t m : ℕ}
    {f : Fin m → RealTest} {C M a B J : ℝ} {x : Site} {D : Finset Site}

theorem enclosure_large (s : ℕ) (hM : 1 ≤ M) : s ≤ enclosure s M := by
  have he := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) s) hM
  exact (Nat.le_floor he).trans (Nat.le_succ _)

theorem domain_subset (s : ℕ) (M : ℝ) : domain s M ⊆ box (enclosure s M) :=
  fun _ h => mem_box_iff_latticeRadius_le.mpr
    ((mem_box_iff_latticeRadius_le.mp h).trans (Nat.le_succ _))

theorem detector_shift (ν : CriticalState) (hs : 0 < s)
    (x : Site) (D : Finset Site) (w : Site → ℝ) :
    ‖detector (translate x D) (strength ν s) w‖ =
      ‖detector D (strength ν s) (fun y => w (y+x))‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [detector_sq ν _ hs,detector_sq ν _ hs]
  symm
  refine Finset.sum_equiv (Equiv.addRight x) (fun y => ?_) (fun _ _ => rfl)
  simp only [mem_translate,Equiv.coe_addRight,add_sub_cancel_right]

def DetectorBound (ν : CriticalState) (C : ℝ) : Prop :=
  ∀ s t : ℕ, 0 < s → s ≤ t → ∀ D : Finset Site, ∀ B : ℝ, 0 ≤ B →
    ∀ w : Site → ℝ, (∀ x ∈ D, |w x| ≤ B) → (∀ x ∈ D, x ∉ box t → w x = 0) →
      ‖detector D (strength ν s) w‖ ≤ C * (B * (t:ℝ)^3 * arm ν t)

theorem detector_bound (ν : CriticalState) : ∃ C > 0, DetectorBound ν C := detector_scale ν

def centeredWeight (x : Site) (w : Site → ℝ) : Site → ℝ := fun _ => w x

def weightError (x : Site) (w : Site → ℝ) : Site → ℝ := w - centeredWeight x w

theorem DetectorBound.locality (hc : DetectorBound ν C) (hs : 0 < s) (hM : 1 ≤ M)
    (hb : 0 ≤ B) (w : Site → ℝ) (hw : ∀ y ∈ domain s M, |w (y+x)| ≤ B) :
    ‖detector (translate x (domain s M)) (strength ν s) w‖ ≤
      C * (B * (enclosure s M:ℝ)^3 * arm ν (enclosure s M)) := by
  rw [detector_shift ν hs]
  exact hc s _ hs (enclosure_large s hM) _ B hb _ hw
    (fun _ hy h => False.elim (h (domain_subset _ _ hy)))

theorem DetectorBound.freeze (hc : DetectorBound ν C) (hs : 0 < s) (hM : 1 ≤ M)
    (hp : Packet (translatedWeight z f a x) a (z a : ℝ) J) (i : Fin m) :
    ‖detector (translate x (domain s M)) (strength ν s)
      (centeredWeight x (meshWeight z a (f i)))‖ ≤
      C * J * amplitude ν a (z a : ℝ) (enclosure s M) := by
  have ha := hp.mesh
  have hz := hp.unit
  have hj := zero_lt_one.trans_le hp.constant
  have hb : 0 ≤ (z a:ℝ)*a^3*J := by positivity
  refine (hc.locality hs hM hb _ (fun _ _ => ?_)).trans_eq ?_
  · simpa only [translatedWeight,zero_add,meshWeight,centeredWeight] using hp.bound i 0
  unfold amplitude
  ring

theorem DetectorBound.error (hc : DetectorBound ν C) (hs : 0 < s) (hM : 1 ≤ M)
    (hp : Packet (translatedWeight z f a x) a (z a : ℝ) J) (i : Fin m) :
    ‖detector (translate x (domain s M)) (strength ν s)
      (weightError x (meshWeight z a (f i)))‖ ≤
      C * J * amplitude ν a (z a : ℝ) (enclosure s M) * (a * enclosure s M) := by
  have ha := hp.mesh
  have hz := hp.unit
  have hj := zero_lt_one.trans_le hp.constant
  have hb : 0 ≤ (z a:ℝ)*a^3*J * (a * enclosure s M) := by positivity
  refine (hc.locality hs hM hb _ (fun y hy => ?_)).trans_eq ?_
  · have hr := mem_box_iff_latticeRadius_le.mp (domain_subset _ _ hy)
    have hx := (hp.diff i y).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr) ha.le) (by positivity))
    simpa only [weightError,Pi.sub_apply,translatedWeight,zero_add,meshWeight,centeredWeight] using hx
  unfold amplitude
  ring

end StressTensor.Contact
end
