module

public import StressTensor.Joint.Fusion.Exchange
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-! A distinct-time configuration admits a left-to-right order.
Any intermediate planes in that order have room for independently
chosen radii. The resulting open cubes are pairwise separated. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Chain

open QFTInfra.Foundation

variable {ι : Type*} {n : ℕ} {q : ι → Point 2} {e : Fin n ≃ ι}
    {b : Fin (n+1) → ℝ} {r : ι → ℝ}

/-- The plane before and the plane after each insertion. -/
def Between (q : ι → Point 2) (e : Fin n ≃ ι) (b : Fin (n+1) → ℝ) : Prop :=
  ∀ i, b i.castSucc < q (e i) 0 ∧ q (e i) 0 < b i.succ

structure Fits (q : ι → Point 2) (e : Fin n ≃ ι) (b : Fin (n+1) → ℝ)
    (r : ι → ℝ) : Prop where
  pos : ∀ u, 0 < r u
  left : ∀ i, r (e i) < q (e i) 0 - b i.castSucc
  right : ∀ i, r (e i) < b i.succ - q (e i) 0

theorem Between.increasing (hb : Between q e b) : StrictMono b :=
  Fin.strictMono_iff_lt_succ.mpr fun i => (hb i).1.trans (hb i).2

theorem Between.ordered (hb : Between q e b) : StrictMono fun i => q (e i) 0 := by
  intro i j hij
  exact ((hb i).2.trans_le (hb.increasing.monotone
    (Fin.succ_le_castSucc_iff.mpr hij))).trans (hb j).1

theorem Fits.between (hr : Fits q e b r) : Between q e b := by
  intro i
  exact ⟨sub_pos.mp ((hr.pos _).trans (hr.left i)), sub_pos.mp ((hr.pos _).trans (hr.right i))⟩

theorem Fits.disjoint (hr : Fits q e b r) : Joint.DisjointRadii q r := by
  have h (i j : Fin n) (hij : i < j) :
      r (e i) + r (e j) < dist (q (e i)) (q (e j)) := by
    have hd := dist_le_pi_dist (q (e i)) (q (e j)) 0
    rw [Real.dist_eq] at hd
    refine lt_of_lt_of_le ?_ ((neg_le_abs _).trans hd)
    have hle := hr.between.increasing.monotone (Fin.succ_le_castSucc_iff.mpr hij)
    linarith only [hr.left j, hr.right i, hle]
  refine ⟨hr.pos, ?_⟩
  intro u v huv
  obtain ⟨i, rfl⟩ := e.surjective u
  obtain ⟨j, rfl⟩ := e.surjective v
  rcases lt_or_gt_of_ne (show i ≠ j from fun h => huv (congrArg e h)) with hij | hij
  · exact h i j hij
  rw [add_comm, dist_comm]
  exact h j i hij

theorem Between.radii (hb : Between q e b) : ∃ r, Fits q e b r := by
  let R (i : Fin n) := min (q (e i) 0 - b i.castSucc) (b i.succ - q (e i) 0)
  have hp (i : Fin n) : 0 < R i := lt_min (sub_pos.mpr (hb i).1) (sub_pos.mpr (hb i).2)
  refine ⟨fun u => R (e.symm u) / 2, fun u => half_pos (hp _), ?_, ?_⟩
  · intro i
    rw [Equiv.symm_apply_apply]
    exact (half_lt_self (hp i)).trans_le (min_le_left _ _)
  intro i
  rw [Equiv.symm_apply_apply]
  exact (half_lt_self (hp i)).trans_le (min_le_right _ _)

/-- Interior cuts at midpoints, with unit margins at the two ends. -/
theorem exists_cuts (ht : StrictMono fun i => q (e i) 0) : ∃ b, Between q e b := by
  cases n with
  | zero => exact ⟨fun _ => 0, fun i => i.elim0⟩
  | succ n =>
    let t (i : Fin (n+1)) := q (e i) 0
    let u (i : Fin (n+1)) := if h : i = Fin.last n then t i + 1
      else (t i + t (i.castPred h).succ) / 2
    let c : Fin (n+2) → ℝ := Fin.cons (t 0 - 1) u
    refine ⟨c, ?_⟩
    intro i
    change c i.castSucc < t i ∧ t i < c i.succ
    constructor
    · cases i using Fin.cases with
      | zero =>
        simp only [c, Fin.castSucc_zero, Fin.cons_zero]
        linarith
      | succ j =>
        have hh : t j.castSucc < t j.succ := ht Fin.castSucc_lt_succ
        simp only [c, Fin.castSucc_succ, Fin.cons_succ, u, Fin.castSucc_ne_last,
          dite_false, Fin.castPred_castSucc]
        linarith
    simp only [c, Fin.cons_succ, u]
    split
    · linarith
    · rename_i hn
      have hlt : i < (i.castPred hn).succ := Nat.lt_succ_self i.val
      have hh : t i < t (i.castPred hn).succ := ht hlt
      linarith

theorem exists_order [Fintype ι] (hc : Fintype.card ι = n)
    (ht : Function.Injective fun u => q u 0) :
    ∃ e : Fin n ≃ ι, StrictMono fun i => q (e i) 0 := by
  classical
  let t (u : ι) := q u 0
  let S := Finset.univ.image t
  let f : ι → ↥S := fun u => ⟨t u, Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩⟩
  have hf : Function.Bijective f := by
    refine ⟨fun i j h => ht (congrArg Subtype.val h), ?_⟩
    intro x
    obtain ⟨i, _, he⟩ := Finset.mem_image.mp x.property
    exact ⟨i, Subtype.ext he⟩
  have hs : S.card = n := (Finset.card_image_of_injective _ (show Function.Injective t from ht)).trans
    (Finset.card_univ.trans hc)
  let a := S.orderIsoOfFin hs
  let g := Equiv.ofBijective f hf
  refine ⟨a.toEquiv.trans g.symm, ?_⟩
  intro i j hij
  change g (g.symm (a i)) < g (g.symm (a j))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact a.strictMono hij

end StressTensor.IsingIII.RealTime.Chain
end
