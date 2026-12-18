module

public import StressTensor.Affine.Edge.Face
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import NonGaussianQFT.Grid.Basic

/-! Cut a translated lattice cube into integer intervals of length w.
On the final interval of each coordinate absorb the residual strip of
width less than w. This avoids small boundary cells for every box size. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Edge

open QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)

variable {l w : ℕ} {D : Finset Site} {a : Site}

def Region (D : Finset Site) (a : Site) (l : ℕ) : Prop :=
  ∀ x : Site, x ∈ D ↔ ∀ i, a i ≤ x i ∧ x i < a i + l

theorem region_box (r : ℕ) : Region (box r) (fun _ => -(r : ℤ)) (2 * r + 1) := by
  intro x
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
  refine forall_congr' fun i => ?_
  omega

theorem region_translate (r : ℕ) (y : Site) :
    Region (translate y (box r)) (fun i => y i - r) (2 * r + 1) := by
  intro x
  rw [mem_translate, region_box r]
  refine forall_congr' fun i => ?_
  simp only [Pi.sub_apply]
  omega

theorem Region.piFinset (h : Region D a l) :
    D = Fintype.piFinset (fun i => Finset.Ico (a i) (a i + l)) := by
  ext x
  simp only [h x, Fintype.mem_piFinset, Finset.mem_Ico]

theorem Region.card (h : Region D a l) : D.card = l^3 := by
  have hc (i : Fin 3) : (Finset.Ico (a i) (a i + l)).card = l := by rw [Int.card_Ico]; omega
  rw [h.piFinset, Fintype.card_piFinset]
  simp only [hc, Fin.prod_const]

/-- The three indices of a full low cell. -/
abbrev Index (l w : ℕ) := Fin 3 → Fin (l / w)

theorem card_index (l w : ℕ) : Fintype.card (Index l w) = (l / w)^3 := by
  simp [Index]

def bucket (hw : 0 < w) (hl : w ≤ l) (t : ℕ) : Fin (l / w) :=
  ⟨min (t / w) (l / w - 1), by have := Nat.div_pos hl hw; omega⟩

def first (k : Fin (l / w)) : ℕ := k.val * w

def past (k : Fin (l / w)) : ℕ :=
  if k.val + 1 = l / w then l else (k.val + 1) * w

theorem past_le (hw : 0 < w) (k : Fin (l / w)) : past k ≤ l := by
  unfold past
  split
  · exact le_rfl
  exact (Nat.le_div_iff_mul_le hw).mp k.isLt

theorem interval_size (hw : 0 < w) (k : Fin (l / w)) :
    first k + w ≤ past k ∧ past k ≤ first k + 2*w := by
  have h₁ := (Nat.le_div_iff_mul_le hw).mp (show k.val + 1 ≤ l/w from k.isLt)
  have h₂ := (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self (l/w))
  unfold first past
  split
  · rename_i he
    rw [← he] at h₂
    simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at h₁ h₂
    omega
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem bucket_eq (hw : 0 < w) (hl : w ≤ l) {t : ℕ} (ht : t < l) (k : Fin (l / w)) :
    bucket hw hl t = k ↔ first k ≤ t ∧ t < past k := by
  have h₁ := Nat.le_div_iff_mul_le (x := k.val) (y := t) hw
  have h₂ : t / w < k.val + 1 ↔ t < (k.val+1)*w := Nat.div_lt_iff_lt_mul hw
  rw [Fin.ext_iff, bucket, first, past]
  dsimp only
  split <;> omega

def cut (D : Finset Site) (a : Site) (hw : 0 < w) (hl : w ≤ l) (i : ↥D) : Index l w :=
  fun d => bucket hw hl (i.val d - a d).toNat

theorem mem_sites {κ : Type} [DecidableEq κ] (π : ↥D → κ) (k : κ) (i : Site) :
    i ∈ sites π k ↔ ∃ hi : i ∈ D, π ⟨i, hi⟩ = k := by
  rw [sites, Finset.mem_image]
  constructor
  · rintro ⟨⟨x,hx⟩, he, rfl⟩
    exact ⟨hx, (UniqueCFT.Sharp.mem_cell π).mp he⟩
  rintro ⟨hi,he⟩
  exact ⟨⟨i,hi⟩, (UniqueCFT.Sharp.mem_cell π).mpr he, rfl⟩

theorem mem_cut (h : Region D a l) (hw : 0 < w) (hl : w ≤ l) (k : Index l w) (i : Site) :
    i ∈ sites (cut D a hw hl) k ↔
      ∀ d, a d + first (k d) ≤ i d ∧ i d < a d + past (k d) := by
  rw [mem_sites]
  constructor
  · rintro ⟨hi,he⟩ d
    have hii := (h i).mp hi d
    have hm := (bucket_eq hw hl (t := (i d - a d).toNat) (by omega) (k d)).mp (congrFun he d)
    omega
  intro hi
  have hD : i ∈ D := (h i).mpr fun d => by
    have := past_le hw (k d)
    have := hi d
    omega
  refine ⟨hD, ?_⟩
  funext d
  have hdi := hi d
  have hdx := (h i).mp hD d
  exact (bucket_eq hw hl (t := (i d - a d).toNat) (by omega) (k d)).mpr (by omega)

theorem cut_rectangle (h : Region D a l) (hw : 0 < w) (hl : w ≤ l) (k : Index l w) :
    Rectangle (sites (cut D a hw hl) k) := by
  refine ⟨fun d => a d + first (k d), fun d => a d + past (k d) - 1, fun i => ?_⟩
  rw [mem_cut h hw hl]
  refine forall_congr' fun d => ?_
  dsimp only
  omega

theorem cut_volume (h : Region D a l) (hw : 0 < w) (hl : w ≤ l) (k : Index l w) :
    w^3 ≤ (sites (cut D a hw hl) k).card := by
  let I (d : Fin 3) := Finset.Ico (a d + first (k d)) (a d + past (k d))
  have he : sites (cut D a hw hl) k = Fintype.piFinset I := by
    ext i
    simp only [mem_cut h hw hl, I, Fintype.mem_piFinset, Finset.mem_Ico]
  rw [he, Fintype.card_piFinset, ← Fin.prod_const]
  apply Finset.prod_le_prod
  intro d _
  rw [show I d = _ from rfl, Int.card_Ico]
  have := interval_size hw (k d)
  omega

theorem cut_diameter (h : Region D a l) (hw : 0 < w) (hl : w ≤ l) (k : Index l w) :
    ∀ i ∈ sites (cut D a hw hl) k, ∀ j ∈ sites (cut D a hw hl) k,
      latticeRadius (j-i) < 2*w := by
  intro i hi j hj
  suffices hv : latticeRadius (j-i) ≤ 2*w-1 by omega
  refine Finset.sup_le fun d _ => ?_
  have h₁ := (mem_cut h hw hl k i).mp hi d
  have h₂ := (mem_cut h hw hl k j).mp hj d
  have hb := interval_size hw (k d)
  simp only [Pi.sub_apply]
  omega

end StressTensor.Affine.Edge
end
