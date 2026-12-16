module

public import UniqueCFT.Lattice.Report.Polymer.Cavity
public import UniqueCFT.Lattice.Report.Polymer.Sampling
public import UniqueCFT.Lattice.Report.Polymer.Rate
import Mathlib.Tactic.Linarith

/-! Local reference data for every choice of pinned holes. A surrounding
three-layer box suffices. One reference distribution is subtracted
before the remaining ring is sampled. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer

open QFTModel.Ising3D Filter
open scoped Classical Topology

variable {A X Y Z W : Type} {p i : Site} {J I S T : Finset Site} {n m : ℕ}
  {r t C D K L : ℝ}

variable {H : Site → Type} [∀ i, Fintype (H i)] {a b : Site → A} {u v : HiddenState H}

open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius_eq_zero)

def cavity (I : Finset Site) (i : Site) := I ∩ around i 2

theorem cavity_mem (hi : i ∈ I) : i ∈ cavity I i :=
  Finset.mem_inter.mpr ⟨hi,mem_around.mpr (by rw [sub_self,latticeRadius_eq_zero.mpr rfl]; decide)⟩

theorem cavity_sub (I : Finset Site) (i : Site) : cavity I i ⊆ I := Finset.inter_subset_left

theorem core_cover (i : Site) : Cover i (around i 3) 8 :=
  Cover.small (fun _ hi => mem_around.mpr ((mem_around.mp hi).trans (by decide)))

namespace Density

structure Reference (w : Density A H) (J : Finset Site) : Prop where
  live : ∀ I, I ⊆ J → Live w I
  bounded : ∀ I, I ⊆ J → ∀ i ∈ I, ∀ a x, ∑ y, ‖field w (cavity I i) i a x y‖ ≤ 1
  display : ∀ I, I ⊆ J → ∀ i ∈ I, Uses (around i 3) (field w (cavity I i) i)
  hidden : ∀ I, I ⊆ J → ∀ i ∈ I, Local (around i 3) (field w (cavity I i) i)
  stable : ∀ I, I ⊆ J → ∀ i ∈ I, ∀ a x y, (∀ j ∈ around i 2, j ∉ I → x j = y j) →
    (∑ z, ‖field w (cavity I i) i a x z - field w (cavity I i) i a y z‖) ≤ Reach.rate

variable {w v : Density A H}

def anchor (I : Finset Site) (u x : HiddenState H) : HiddenState H :=
  fun i => if i ∈ I then u i else x i

def baseline (w : Density A H) (I : Finset Site) (i : Site) (u : HiddenState H) :
    Table A (HiddenState H) (H i) :=
  fun a x => field w (cavity I i) i a (anchor I u x)

theorem baseline_constant (w : Density A H) (I : Finset Site) (i : Site) (u : HiddenState H)
    (h : Live v I) : expect v I (baseline w I i u) = baseline w I i u := by
  funext a x y
  have he (z : HiddenState H) (t : HiddenState H) (he : ∀ k, k ∉ I → z k = t k) :
      baseline w I i u a z y = baseline w I i u a t y := by
    have ha : anchor I u z = anchor I u t := by
      funext k
      by_cases hk : k ∈ I
      · simp [anchor,hk]
      simp [anchor,hk,he _ hk]
    rw [baseline,ha,baseline]
  rw [expect,total_factor _ _ he]
  exact mul_div_cancel_left₀ _ (h a x)

variable (h : Reference w J) (hI : I ⊆ J) (hi : i ∈ I) (u : HiddenState H)

include h hI hi

theorem Reference.baseline_bound :
    Bound radius i (around i 3) (baseline w I i u) (radius^8 * 1) := by
  refine Bound.atom (core_cover _) (Finset.Subset.refl _) ?_ zero_le_one
    (fun a x => h.bounded I hI i hi a (anchor I u x))
  intro a b he
  exact funext fun x => congrFun (h.display I hI i hi a b he) (anchor I u x)

theorem Reference.difference_bound :
    Bound radius i (around i 3) (field w (cavity I i) i - baseline w I i u)
      (radius^8 * Reach.rate) := by
  refine Bound.atom (core_cover _) (Finset.Subset.refl _) ?_ Reach.rate_pos.le ?_
  · intro a b he
    have hb : baseline w I i u a = baseline w I i u b :=
      funext fun x => congrFun (h.display I hI i hi a b he) (anchor I u x)
    simp only [Pi.sub_apply,h.display I hI i hi a b he,hb]
  · intro a x
    exact h.stable I hI i hi a x (anchor I u x) fun _ _ hj => by simp [anchor,hj]

theorem Reference.difference_local :
    Local (around i 3) (field w (cavity I i) i - baseline w I i u) := by
  intro a x y he
  have he' : ∀ j ∈ around i 3, anchor I u x j = anchor I u y j := by
    intro j hj
    simp [anchor,he j hj]
  simp only [Pi.sub_apply,baseline,h.hidden I hI i hi a x y he,
    h.hidden I hI i hi a _ _ he']

include u in
theorem Reference.leading (hv : Independent (cavity I i) v) (hl : Live (w*v) I)
    (he : ∀ j ∈ I, Regular (w*v) (I.erase j) radius budget)
    (hc : Control (w*v) I radius D) (hd : 1 ≤ D) :
    Bound radius i ∅ (field (w*v) I i) (leading D) := by
  have h₁ := h.baseline_bound hI hi u
  have h₂ := first (zero_le_one.trans radius_gt.le) budget_gt.le hl he hc hd
    (h.difference_local hI hi u) (h.difference_bound hI hi u)
  rw [expect_sub,baseline_constant _ _ _ _ hl,← field_cavity w (cavity_mem hi)
    (cavity_sub I i) (h.live _ ((cavity_sub I i).trans hI)) hv] at h₂
  have hh := h₁.add h₂
  rw [add_sub_cancel] at hh
  refine (hh.weaken (Finset.empty_subset _)).mono (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ budget_gt.le (around_card i))
      (mul_nonneg (by positivity) Reach.rate_pos.le)) (zero_le_one.trans hd)))

end Density

end UniqueCFT.Report.Polymer
end
