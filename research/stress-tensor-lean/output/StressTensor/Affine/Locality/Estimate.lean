module

public import StressTensor.Affine.Locality.Rectangle
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! The two quantitative estimates used by the grid and precision
exchange arguments. Arbitrary prescribed nonnegative real exponents are
available at the level of the original, finite sets of observations. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Locality

open Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Observation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius latticeRadius_eq_zero)

structure Scale (ν : CriticalState) (s : ℕ) (α d B N l H K C : ℝ) : Prop where
  hs : 0 < s
  hl : l ≤ 1
  hK : 0 < K
  hC : 0 < C
  hB : 0 < B
  hN : 0 ≤ N
  part : PartitionAt s l H K
  patch : Patch ν s α d l (H*B) (N+7) C

variable {ν : CriticalState} {s : ℕ} {α d B N l H K C : ℝ} {A : Tensor}

theorem scale (ν : CriticalState) (hα : 0 < α) (hd : 0 < d) (hB : 0 < B) (hN : 0 ≤ N) :
    ∃ l H K C : ℝ, 0 < K ∧ 0 < C ∧ ∀ᶠ s : ℕ in atTop, Scale ν s α d B N l H K C := by
  obtain ⟨l, hl, hl', h⟩ := patch ν hα hd (show 0 ≤ N+7 by positivity)
  obtain ⟨H,K,hH,hK,hpart⟩ := partition_at hl hl'
  obtain ⟨C,hC,hp⟩ := h (H*B) (by positivity)
  refine ⟨l,H,K,C,hK,hC,?_⟩
  filter_upwards [hpart,hp,eventually_gt_atTop (0:ℕ)] with s ha hb hs
  exact ⟨hs, hl', hK, hC, hB, hN, ha, hb⟩

theorem velocity_moderate (A : Tensor) :
    ∃ B : ℝ, 0 < B ∧ ∀ s : ℕ, ∀ z : Site, Moderate z s B (velocity A z) := by
  let B := 1 + ∑ i, ∑ j, |A i j|
  have hb : 0 < B := by unfold B; positivity
  have hA (i j) : |A i j| ≤ B :=
    (Finset.single_le_sum (f := fun k => |A i k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
      ((Finset.single_le_sum (f := fun k => ∑ j, |A k j|) (fun _ _ => by positivity)
        (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))
  refine ⟨B, hb, fun s z => ⟨?_, Partition.velocity_lipschitz hA z⟩⟩
  intro j
  refine (Partition.velocity_bound hA z z j).trans ?_
  rw [sub_self, latticeRadius_eq_zero.mpr rfl, Nat.cast_zero, mul_zero]
  positivity

theorem Scale.spatial (h : Scale ν s α d B N l H K C) (hv : ∀ z, Moderate z s B (velocity A z)) :
    Spatial ν A s α d N (total K (factor C (N+7))) := by
  intro D x y L hL hD hx z hz a b c f ha hb hc hf hab hcf hac hbf
  let R := (averaged ν D).action h.patch h.hs h.hl
  have he := layout_spatial R hL hD hx ha hb hc hf hab hcf hac hbf
    (averaged_bridge ha.allowed hb.allowed) (averaged_bridge hc.allowed hf.allowed)
    (averaged_bridge ha.allowed hc.allowed) (averaged_bridge hb.allowed hf.allowed)
  have hzy : (latticeRadius (z-y):ℝ) ≤ latticeRadius (x-y) := by
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact le_rfl
    obtain rfl := Finset.mem_singleton.mp hz
    rw [sub_self, latticeRadius_eq_zero.mpr rfl, Nat.cast_zero]
    positivity
  exact he.estimate h.hs h.hl h.hK h.hC h.hB.le h.hN h.part hzy (hv z)

theorem Scale.shrink (h : Scale ν s α d B N l H K C) (hv : ∀ z, Moderate z s B (velocity A z)) :
    Shrink ν A s α d N (total K (factor C (N+7))) := by
  intro D E hE y L W hW hn hD hw a b a' b' ha hb hab ha' hb'
  let R := (averaged ν D).action h.patch h.hs h.hl
  have hba : Change b a y s := fun i hi => ⟨(hab i hi).1.symm, (hab i hi).2.symm⟩
  have he := layout_crop R hW hn hD hw hb ha hba
    (averaged_bridge hb.allowed (hb.allowed.crop E)) (averaged_bridge ha.allowed (ha.allowed.crop E))
    (averaged_bridge hb.allowed ha.allowed)
    (averaged_bridge (hb.allowed.crop E) (ha.allowed.crop E))
  refine (he.shrink h.hs h.hl h.hK h.hC h.hB.le h.hN h.part (hv y)).congr (.of_forall fun σ => ?_)
  let v := velocity A y
  change ((a.crop E).read ν v σ - a.read ν v σ) - ((b.crop E).read ν v σ - b.read ν v σ) =
    (b.read ν v σ - a.read ν v σ) - (b'.read ν v σ - a'.read ν v σ)
  rw [ha'.crop_read, hb'.crop_read]
  abel

theorem Scale.raw (h : Scale ν s α d B N l H K C) (hv : ∀ z, Moderate z s B (velocity A z)) :
    RawShrink ν A s α d N (total K (factor C (N+7))) := by
  intro D E _ y L W hW hn hD hw b T U hu hpos hlo ht
  let R := (Locality.raw ν D).action h.patch h.hs h.hl
  let q : Setting D := ⟨b,U⟩
  let r : Setting D := ⟨b,T⟩
  have hq : Valid ν s α d q := ⟨hu,hpos,hlo⟩
  have hr : Valid ν s α d r := ⟨hu,hpos,hlo⟩
  have hqr : Change q r y s := fun i hi => ⟨rfl, (ht i hi).symm⟩
  have he := layout_crop R hW hn hD hw hq hr hqr
    (raw_crop hq.allowed E) (raw_crop hr.allowed E)
    (raw_mask hq.allowed rfl) (raw_mask (hq.allowed.crop E) rfl)
  refine (he.shrink h.hs h.hl h.hK h.hC h.hB.le h.hN h.part (hv y)).congr (.of_forall fun z => ?_)
  let v := velocity A y
  change (spinScore ν (padded E b) v 0 T z - spinScore ν b v 0 T z) -
    (spinScore ν (padded E b) v 0 U z - spinScore ν b v 0 U z) = _
  dsimp only
  abel

theorem estimates (ν : CriticalState) (A : Tensor) (hα : 0 < α) (hd : 0 < d) :
    Estimates ν A α d := by
  intro N hN
  obtain ⟨B,hB,hv⟩ := velocity_moderate A
  obtain ⟨l,H,K,C,hK,hC,h⟩ := scale ν hα hd hB hN
  refine ⟨_, sum_pos hK hC N, ?_⟩
  filter_upwards [h] with s hs
  exact ⟨hs.spatial (hv s), hs.shrink (hv s)⟩

theorem raw_estimate (ν : CriticalState) (A : Tensor) (hα : 0 < α) (hd : 0 < d) :
    RawEstimate ν A α d := by
  intro N hN
  obtain ⟨B,hB,hv⟩ := velocity_moderate A
  obtain ⟨l,H,K,C,hK,hC,h⟩ := scale ν hα hd hB hN
  refine ⟨_, sum_pos hK hC N, ?_⟩
  filter_upwards [h] with s hs
  exact hs.raw (hv s)

end StressTensor.Affine.Locality
end
