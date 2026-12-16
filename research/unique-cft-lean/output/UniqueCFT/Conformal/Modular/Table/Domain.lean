module

public import UniqueCFT.Conformal.Modular.Table.Continue
public import UniqueCFT.Geometry.RayCut.Schedule
public import UniqueCFT.Geometry.RayCut.Reserve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The actual first run in its moving frame. The region includes the
whole open arm and all of its step disks. This representative is adapted
to both local generation and the two geometric limits. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Table

open Geometry.Pulse Geometry.Wedge Geometry.RayCut Entropy.Pulse Set Filter
open scoped Topology

variable {R h τ k : ℝ} {m i : ℕ} (s : Speed R h τ k)

def runBody (R h τ k : ℝ) (m : ℕ) : Set Point :=
  pulseArm R (m*h) h τ k true ∪ ⋃ j : ℕ, ⋃ _ : j ≤ m, stepMove h τ k j '' disk R

def runDomain (R h τ k : ℝ) (m i : ℕ) : Set Point :=
  railFrame R '' (stepMove h τ k (-(i:ℤ)) '' runBody R h τ k m)

theorem stepMove_open (h τ k : ℝ) (i : ℤ) {A : Set Point} (ha : IsOpen A) :
    IsOpen (stepMove h τ k i '' A) := by
  let f : Point ≃ₜ Point :=
    { toFun := stepMove h τ k i
      invFun := stepMove h τ k (-i)
      left_inv := by intro p; simp [stepMove_comp]
      right_inv := by intro p; simp [stepMove_comp]
      continuous_toFun := by unfold stepMove move; fun_prop
      continuous_invFun := by unfold stepMove move; fun_prop }
  exact f.isOpenMap _ ha

theorem runBody_open (R h τ k : ℝ) (m : ℕ) : IsOpen (runBody R h τ k m) :=
  (isOpen_arm _ _ _ _ _).union (isOpen_iUnion fun _ =>
    isOpen_iUnion fun _ => stepMove_open _ _ _ _ (isOpen_disk _))

theorem runDomain_open (R h τ k : ℝ) (m i : ℕ) : IsOpen (runDomain R h τ k m i) :=
  isOpen_railFrame R (stepMove_open _ _ _ _ (runBody_open _ _ _ _ _))

theorem runBody_disk {j : ℕ} (hj : j ≤ m) :
    stepMove h τ k j '' disk R ⊆ runBody R h τ k m :=
  fun _ hp => Or.inr (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj, hp⟩⟩)

theorem runDomain_disk (hi : i ≤ m) : central R ⊆ runDomain R h τ k m i := by
  intro p hp
  refine ⟨_, ⟨_, runBody_disk hi ⟨place R p, hp, rfl⟩, rfl⟩, ?_⟩
  rw [stepMove_comp, neg_add_cancel, stepMove_zero, place_eq_railFrame, railFrame_twice]

include s in
theorem runDomain_screened (hm : 0 < m) : Screened R h τ k (runDomain R h τ k m i) := by
  refine ⟨runDomain_open _ _ _ _ _ _, ?_⟩
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  have he : |p.2.2| < R ∧ ∀ u : ℝ, u = R ∨ u = -R →
      ∀ a : ℝ, spacelike p (tip R h τ k a u) := by
    rcases hp with hp | hp
    · exact ⟨(show p ∈ rawArm R (m*h) true (bend h τ k) (drift h τ k) from
        interior_subset hp).1.1, fun _ hu => arm_tip s hm hp hu⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hp
      obtain ⟨_, y, hy, rfl⟩ := mem_iUnion.mp hj
      exact ⟨(mem_disk_iff.mp hy).1, fun _ hu a =>
        stepMove_space s.step _ a (disk_tip s hy hu)⟩
  obtain ⟨hl,hu⟩ := abs_lt.mp he.1
  refine ⟨sub_pos.mpr hu, show R - p.2.2 < 2 * R by linarith, fun t => ?_⟩
  exact ⟨(spacelike_railFrame _ _ _).mpr (stepMove_space s.step _ t (he.2 _ (.inl rfl))),
    (spacelike_railFrame _ _ _).mpr (stepMove_space s.step _ t (he.2 _ (.inr rfl)))⟩

/-- The marked step is a third of the run length from either end. -/
def Middle (m i : ℕ) : Prop := m ≤ 3*i ∧ 3*i ≤ 2*m

theorem Middle.le (hi : Middle m i) : i ≤ m := by unfold Middle at hi; omega

theorem Middle.bounds (hi : Middle m i) (hh : 0 < h) :
    m*h/3 ≤ i*h ∧ i*h ≤ 2*(m*h)/3 := by
  have h₁ : (m:ℝ) ≤ 3*i := by exact_mod_cast hi.1
  have h₂ : 3*(i:ℝ) ≤ 2*m := by exact_mod_cast hi.2
  constructor <;> linarith only [mul_le_mul_of_nonneg_right h₁ hh.le,
    mul_le_mul_of_nonneg_right h₂ hh.le]

theorem Middle.index (hi : Middle m i) (hh : 0 < h) {j : ℤ} (hj : |j*h| ≤ m*h/3) :
    ∃ n : ℕ, n ≤ m ∧ -(i:ℤ) + n = j := by
  have he := hi.bounds hh
  have hz : (0:ℝ) ≤ (i:ℝ) + j := by
    apply nonneg_of_mul_nonneg_left _ hh
    linarith only [he.1, (abs_le.mp hj).1]
  have hm : (i:ℝ) + j ≤ m := by
    apply le_of_mul_le_mul_right _ hh
    linarith only [he.2, (abs_le.mp hj).2]
  have hz' : (0 : ℤ) ≤ i + j := by exact_mod_cast hz
  have hm' : (i : ℤ) + j ≤ m := by exact_mod_cast hm
  exact ⟨((i:ℤ) + j).toNat, by omega, by omega⟩

theorem stepMove_end (hh : 0 < h) (ht : 0 < τ) (ht' : τ < 1 / 4) (k : ℝ) (j : ℤ) :
    stepMove h τ k j = move (j*h) (bend h τ k (j*h)) (drift h τ k (j*h)) := by
  have hb := bend_shoulder k j hh ht ht' (x := 0) (by simp [mul_nonneg ht.le hh.le])
  have hd := drift_shoulder k j hh ht ht' (x := 0) (by simp [mul_nonneg ht.le hh.le])
  simp only [add_zero, mul_zero] at hb hd
  rw [stepMove, hb, hd]

theorem runDomain_covers (r : Schedule R) {m i : ℕ → ℕ}
    (hi : ∀ n, Middle (m n) (i n)) (hl : Tendsto (fun n => m n * r.h n) atTop atTop) :
    Covers R (fun n => runDomain R (r.h n) (r.τ n) (r.k n) (m n) (i n)) := by
  apply r.covers_steps
  intro T
  filter_upwards [hl.eventually (eventually_ge_atTop (3 * T))] with n hn
  intro j hj
  obtain ⟨a, ha, hja⟩ := (hi n).index (r.step n) (j := j) (by linarith only [hj, hn])
  rintro _ ⟨p,hp,rfl⟩
  refine ⟨_, ⟨_, runBody_disk ha ⟨p,hp,rfl⟩,rfl⟩, ?_⟩
  rw [stepMove_comp, hja, stepMove_end (r.step n) (r.shoulder n) (r.short n)]
  rfl

end UniqueCFT.Modular.Table
end
