module

public import UniqueCFT.Lattice.Report.Polymer.Background
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite preliminary bound suffices for a linear bootstrap. The
initial bound can be arbitrarily poor and drops out of the conclusion. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer

open QFTModel.Ising3D Filter
open scoped Classical Topology

variable {A X Y Z W : Type} {p i : Site} {J I S T : Finset Site} {n m : ℕ}
  {r t C D K L : ℝ}

variable {H : Site → Type} [∀ i, Fintype (H i)] {a b : Site → A} {u v : HiddenState H}

namespace Density

variable {w v : Density A H}

def Supported (S : Finset Site) (w : Density A H) : Prop :=
  ∀ a b x y, (∀ i ∈ S, a i = b i) → (∀ i ∈ S, x i = y i) → w a x = w b y

omit [∀ i, Fintype (H i)] in
theorem Supported.mono (h : Supported S w) (ht : S ⊆ T) : Supported T w :=
  fun a b x y ha hx => h a b x y (fun i hi => ha i (ht hi)) (fun i hi => hx i (ht hi))

omit [∀ i, Fintype (H i)] in
theorem Supported.product (h : Supported S w) (g : Supported T v) : Supported (S ∪ T) (w*v) :=
  fun a b x y ha hx => congrArg₂ (· * ·)
    ((h.mono Finset.subset_union_left) a b x y ha hx)
    ((g.mono Finset.subset_union_right) a b x y ha hx)

theorem Supported.mass (h : Supported S w) (I : Finset Site) : Supported S (mass w I) := by
  intro a b x y ha hx
  refine Finset.sum_congr rfl fun z _ => h _ _ _ _ ha ?_
  intro i hi
  by_cases he : i ∈ I
  · rw [fill_mem _ _ he,fill_mem _ _ he]
  rw [fill_out _ _ he,fill_out _ _ he,hx i hi]

theorem Supported.field_congr {v' : HiddenState H} (h : Supported S w) (I : Finset Site) (i : Site)
    (ha : ∀ j ∈ S, a j = b j) (hx : ∀ j ∈ S, u j = v' j) :
    field w I i a u = field w I i b v' := by
  funext y
  refine congrArg₂ (· / ·) ?_ (h.mass I _ _ _ _ ha hx)
  refine h.mass _ _ _ _ _ ha ?_
  intro j hj
  by_cases e : j = i
  · subst j; simp
  rw [Function.update_of_ne e,Function.update_of_ne e,hx j hj]

variable [Fintype A]

theorem Supported.initial (h : Supported S w) (I : Finset Site)
    (o : A) (u : HiddenState H) (i : Site) :
    ∃ C, Bound radius i ∅ (field w I i) C := by
  obtain ⟨m,hc⟩ := Cover.finite i S
  let ax : (↥S → A) → Site → A := fun t j => if hj : j ∈ S then t ⟨j,hj⟩ else o
  let costs (z : (↥S → A) × Patch H S) :=
    ∑ y, ‖field w I i (ax z.1) (fill u z.2) y‖
  have hp (z) : 0 ≤ costs z := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨_,Bound.atom hc (Finset.empty_subset _) ?_
    (Finset.sum_nonneg (s := Finset.univ) (fun z _ => hp z)) ?_⟩
  · exact fun a b ha => funext fun x => h.field_congr I i ha (fun _ _ => rfl)
  intro a x
  let t : (↥S → A) × Patch H S := (fun j => a j.val,fun j => x j.val)
  have he : field w I i a x = field w I i (ax t.1) (fill u t.2) :=
    h.field_congr I i (fun j hj => by simp [ax,t,hj]) (fun j hj => (fill_mem u t.2 hj).symm)
  rw [he]
  exact Finset.single_le_sum (f := costs) (fun z _ => hp z) (Finset.mem_univ t)

theorem Supported.bootstrap (h : Supported S w) (o : A) (u : HiddenState H)
    (hh : ∀ D, budget ≤ D → Control w I radius D →
      Control w I radius (budget + (D-budget)/2)) : Control w I radius budget := by
  choose cost hc using h.initial I o u
  have hp (i) := (hc i).nonneg (zero_le_one.trans radius_gt.le)
  let c := ∑ i ∈ I, cost i
  let d (k : ℕ) := budget + c*(1/2:ℝ)^k
  have hc' : 0 ≤ c := Finset.sum_nonneg fun i _ => hp i
  have h₀ : 0 ≤ budget := zero_le_one.trans budget_gt.le
  have hu (k : ℕ) : Control w I radius (d k) := by
    induction k with
    | zero =>
      intro i hi
      rw [show d 0 = budget+c by simp [d]]
      exact (hc i).mono (le_add_of_nonneg_of_le h₀
        (Finset.single_le_sum (f := cost) (fun j _ => hp j) hi))
    | succ k ih =>
      have hd : budget ≤ d k := le_add_of_nonneg_right (by positivity)
      rw [show d (k+1) = budget + (d k-budget)/2 by unfold d; rw [pow_succ]; ring]
      exact hh _ hd ih
  intro i hi
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul c).const_add budget
  rw [mul_zero,add_zero] at ht
  exact Bound.limit (fun _ => field w I i) d (fun k => hu k i hi)
    (fun _ _ _ => tendsto_const_nhds) ht

end Density

end UniqueCFT.Report.Polymer
end
