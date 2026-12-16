module

public import UniqueCFT.Entropy.Loop.Column.ProximityLayer
public import UniqueCFT.Entropy.Inner.Crown.Read
public import UniqueCFT.Entropy.Inner.Rectangle.Clip
public import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At most one finite net per tip and dyadic layer suffices. Discard
every disk whose fourfold enlargement meets the second region. Each
point of the first region retains at least one covering disk. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Column.Proximity

open Real Finset Half Inner.Polygon.Rectangle UniqueCFT.Entropy.Partition
open scoped Classical

def disks (Q : Set ℂ) (T F : Finset ℂ) (R δ K : ℝ) : Finset Disk := by
  classical
  let J := T ×ˢ (range (levels (R/δ)) ×ˢ F)
  let v := fun z : ℂ × ℕ × ℂ =>
    (z.1 + (radius K δ z.2.1 : ℂ) * z.2.2,radius K δ z.2.1)
  exact (J.image v).filter fun z => ∀ w ∈ Q, 4*z.2 ≤ ‖w-z.1‖

variable {P Q : Set ℂ} {T F : Finset ℂ} {R δ K : ℝ}

theorem disk_count :
    (disks Q T F R δ K).card ≤ T.card * (levels (R/δ) * F.card) := by
  unfold disks
  exact (card_filter_le _ _).trans (card_image_le.trans_eq (by simp))

theorem disk_size (hk : 0 < K) (hd : 0 < δ) (z : Disk) (hz : z ∈ disks Q T F R δ K) :
    δ/(5*K) ≤ z.2 := by
  classical
  obtain ⟨v,_,rfl⟩ := mem_image.mp (mem_filter.mp hz).1
  exact first_le hk hd _

theorem disk_far (z : Disk) (hz : z ∈ disks Q T F R δ K) : ∀ w ∈ Q, 4*z.2 ≤ ‖w-z.1‖ :=
  (mem_filter.mp hz).2

theorem cover (h : Proximity P Q T R δ K) (hf : Net K F)
    (hk : 0 < K) (hd : 0 < δ) (hr : δ ≤ R) {z : ℂ} (hz : z ∈ P) :
    ∃ D ∈ disks Q T F R δ K, ‖z-D.1‖ ≤ D.2 := by
  classical
  obtain ⟨t,ht,hu,hg⟩ := h z hz
  obtain ⟨j,hj,hl,hh⟩ := dyadic hk hd (le_max_left δ _) (max_le hr hu)
  have hp := (show 0 < δ/(5*K) by positivity).trans_le (first_le hk hd j)
  obtain ⟨w,hw,hw'⟩ := hf.approximate hp ((le_max_right δ _).trans hh)
  let D : Disk := (t + (radius K δ j : ℂ) * w,radius K δ j)
  refine ⟨D,mem_filter.mpr ⟨mem_image.mpr ⟨(t,j,w),mem_product.mpr ⟨ht,
    mem_product.mpr ⟨mem_range.mpr hj,hw⟩⟩,rfl⟩,?_⟩,hw'⟩
  intro q hq
  have he : 5*D.2 ≤ dist z q := by
    apply le_of_mul_le_mul_left _ hk
    rw [mul_left_comm,← mul_assoc]
    exact hl.trans (hg q hq)
  have ha := dist_triangle_right z q D.1
  rw [dist_eq_norm z D.1,dist_eq_norm q D.1] at ha
  change ‖z-D.1‖ ≤ D.2 at hw'
  linarith only [ha,hw',he]

variable {ι : Type*} [DecidableEq ι] {U : Finset ι}
    {S : Finset ι → Finset ι → ℝ} {p : ι → ℂ} {e : ℝ}

theorem budget (h : Proximity P Q T R δ K) (hf : Net K F)
    (hk : 0 < K) (hd : 0 < δ) (hr : δ ≤ R) (he : 0 ≤ e)
    (hl : Law U S) (hb : DiskBudget U S p e (δ/(5*K))) :
    Budget U S (clip U p P) (clip U p Q)
      ((levelCost * (F.card+1) * (3*e)) * T.card * (1+log (2+R/δ))) := by
  have ht := hb.cover (J := disks Q T F R δ K) hl (by positivity)
    (sub _ _ _) (sub _ _ _) (Inner.Polygon.Rectangle.disjoint _ _ (h.disjoint hd)) (disk_size hk hd)
    (fun D hD _ hi => disk_far D hD _ ((mem_clip _ _).mp hi).2)
    (fun _ hi => h.cover hf hk hd hr ((mem_clip _ _).mp hi).2)
  refine ⟨ht.disjoint,fun Z hZ => (ht.bound Z hZ).trans ?_⟩
  have hc := Nat.cast_le (α := ℝ) |>.mpr (disk_count (Q := Q) (T := T) (F := F)
    (R := R) (δ := δ) (K := K))
  push_cast at hc
  have hs := levels_le (div_pos (hd.trans_le hr) hd)
  have hu := mul_le_mul_of_nonneg_left (mul_le_mul hs
    (le_add_of_nonneg_right zero_le_one : (F.card:ℝ) ≤ F.card + 1)
    (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hs)) (Nat.cast_nonneg T.card)
  exact (mul_le_mul_of_nonneg_right (hc.trans hu) (show 0 ≤ 3*e by positivity)).trans_eq (by ring)

end UniqueCFT.Entropy.Sweep.Column.Proximity
end
