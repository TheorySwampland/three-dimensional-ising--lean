module

public import StressTensor.Ward.Quadratic.Extension
public import StressTensor.Ward.Remainder.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The comparison of the physical experiment and its centered
truncation. For a center in the outer half the truncated experiment
is identically zero, and the remote estimate is applied to the whole
experiment instead. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward.Quadratic

open QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)

open StressTensor.Affine.Locality (Window RawCrop RawFar)
open StressTensor.Contact (physicalBox)
open StressTensor.Ward.Remainder (reading window window_subset)
open UniqueCFT.Observation (L2Bound)
open IsingI.Harnack (radius_triangle radius_symm)

variable {R a M N B C : ℝ} {s n : ℕ} {o : Site} {ν : CriticalState}

theorem triangle (i j k : Site) :
    (latticeRadius (i-k) : ℝ) ≤ latticeRadius (i-j) + (latticeRadius (j-k) : ℝ) := by
  exact_mod_cast radius_triangle i j k

theorem full_window (hR : 0 < R) (ha : 0 < a) :
    Window (physicalBox R a) 0 (R/a) := by
  refine ⟨fun i hi => mem_box_iff_latticeRadius_le.mpr
    (Nat.le_floor (by simpa only [sub_zero] using hi)), fun i hi => ?_⟩
  rw [sub_zero]
  linarith [in_physical hR ha hi, show 0 < R/a by positivity]

theorem inner_window (hR : 0 < R) (ha : 0 < a)
    (ho : (latticeRadius o : ℝ) ≤ R/a/2) :
    Window (physicalBox R a) o (R/a/2) := by
  constructor
  · intro i hi
    have ht := triangle i o 0
    rw [sub_zero, sub_zero] at ht
    exact mem_box_iff_latticeRadius_le.mpr (Nat.le_floor (by linarith))
  intro i hi
  have ht := triangle i 0 o
  rw [radius_symm 0 o, sub_zero, sub_zero] at ht
  linarith [in_physical hR ha hi, show 0 < R/a by positivity]

theorem local_window {D : Finset Site} {L : ℝ} (hD : Window D o L)
    (hM : 1 ≤ M) (hl : (s : ℝ) * M ≤ L) :
    Window (window D s M o) o (s * M) := by
  have hp : 0 ≤ (s : ℝ) * M := by positivity
  constructor
  · intro i hi
    exact Finset.mem_inter.mpr ⟨hD.inside _ (hi.trans hl),
      mem_translate.mpr (mem_box_iff_latticeRadius_le.mpr (Nat.le_floor hi))⟩
  intro i hi
  have hr := mem_box_iff_latticeRadius_le.mp (mem_translate.mp (Finset.mem_inter.mp hi).2)
  have hr' := (Nat.cast_le (α := ℝ) |>.mpr hr).trans (Nat.floor_le hp)
  linarith

theorem remote_center {D : Finset Site} {L : ℝ}
    (ho : L/2 ≤ (latticeRadius o : ℝ)) (hM : 1 ≤ M) (hl : (s : ℝ)*M < L/4)
    {i : Site} (hi : i ∈ window D s M o) : L/4 < (latticeRadius i : ℝ) := by
  have ht := triangle o i 0
  rw [radius_symm o i, sub_zero, sub_zero] at ht
  have hr := mem_box_iff_latticeRadius_le.mp (mem_translate.mp (Finset.mem_inter.mp hi).2)
  have hr' := (Nat.cast_le (α := ℝ) |>.mpr hr).trans (Nat.floor_le (by positivity))
  linarith

theorem reading_zero (ν : CriticalState) {D E : Finset Site} (h : E ⊆ D) (o : Site)
    {u : Variation} (hz : ∀ i ∈ E, u.1 i = 0 ∧ u.2 i = 0) (x : SpinConfiguration × Noise D) :
    reading ν h s o u x = 0 := by
  have he : ∀ i ∈ E, u.1 i = (0 : ℝ) • u.1 i ∧ u.2 i = (0 : ℝ) • u.2 i := by
    simpa only [zero_smul] using hz
  unfold reading
  rw [Affine.fluctuation_congr (u := u.1) (v := (0 : ℝ) • u.1)
    (γ := u.2) (δ := (0 : ℝ) • u.2) ν _ _ _ he, fluctuation_smul, zero_mul]

theorem reading_extend (ν : CriticalState) (hR : 0 < R) (ha : 0 < a)
    {E : Finset Site} (h : E ⊆ physicalBox R a) (o : Site) (u : Variation)
    (x : SpinConfiguration × Noise (physicalBox R a)) :
    reading ν h s o (extend R a u) x = reading ν h s o u x :=
  Affine.fluctuation_congr ν _ _ _ (fun _ hi => extend_on hR ha u (h hi)) _ _

theorem crop_bound {V : ℝ → Site → Variation}
    (hR : 0 < R) (ha : 0 < a) (hL : 1 ≤ R/a) (hC : 0 ≤ C)
    (hs : 0 < s) (hM : 1 ≤ M) (hl : (s : ℝ)*M < R/a/4)
    (hN : 0 ≤ N) (hB : 0 < B)
    (hc : RawCrop ν s 1 1 (1 + C * (4 * R)^n) N B)
    (hf : RawFar ν s 1 1 (1 + C * (4 * R)^n) N B)
    (hv : Remote R V) (ho : o ∈ physicalBox (2*R) a)
    (hord : OrderBound n C a o (V a o)) (hslope : SlopeBound n C a o (V a o)) :
    let D := physicalBox R a
    L2Bound (ν.val.toMeasure.prod (noise D))
      (fun x => reading ν (Finset.Subset.refl D) s o (V a o) x -
        reading ν (window_subset D s M o) s o (V a o) x) (B * M ^ (-N)) := by
  let D := physicalBox R a
  let hE := window_subset D s M o
  let v := extend R a (V a o)
  have hsm := extend_smooth (s := s) hR ha hC ho hord hslope
  have hs' : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have hsl : (s : ℝ) ≤ s * M := le_mul_of_one_le_right hs'.le hM
  have hfull (x : SpinConfiguration × Noise D) : fluctuation ν D (Affine.strength ν s) v.1 v.2
      (Affine.label D s o) (Affine.origin D s o) x.1 x.2 =
      reading ν (Finset.Subset.refl D) s o (V a o) x :=
    reading_extend ν hR ha (Finset.Subset.refl D) o _ x
  rcases le_total (latticeRadius o : ℝ) (R/a/2) with hnear | hfar
  · have hD := inner_window hR ha hnear
    have hlocal := local_window (s := s) hD hM (by linarith)
    have he := hc.noisy le_rfl le_rfl hs hE hD hlocal hsl (by linarith) hsm
    rw [mul_div_cancel_left₀ M hs'.ne'] at he
    exact he.congr (.of_forall fun x => congrArg₂ (· - ·) (hfull x) (reading_extend ν hR ha hE o _ x))
  have hz := extend_far hv hR ha hL hfar
  have hmax : (latticeRadius o : ℝ) ≤ 16 * (R/a) := by
    have hh := in_physical (by positivity) ha ho
    rw [mul_div_assoc] at hh
    linarith
  have he := hf.noisy le_rfl le_rfl hs (full_window hR ha) (by linarith) hfar hmax hsm hz
  have hm : M ≤ R/a/s := (le_div_iff₀' hs').mpr (by linarith)
  have hb := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hM) hm (neg_nonpos.mpr hN)) hB.le
  refine (he.mono hb).congr (.of_forall fun x => ?_)
  have he₀ := reading_zero (s := s) ν hE o (u := v)
    (fun i hi => hz i (remote_center hfar hM hl hi)) x
  have hz' : reading ν hE s o (V a o) x = 0 :=
    (reading_extend ν hR ha hE o _ x).symm.trans he₀
  exact (hfull x).trans ((sub_eq_self.mpr hz').symm)

end StressTensor.Ward.Quadratic
end
