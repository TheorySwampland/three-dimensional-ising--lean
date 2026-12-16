module

public import UniqueCFT.Analysis.Rigidity.Velocity.ProjectPair
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity

/-! A family of local projections with unrelated slopes may be
applied in increasing slope order. Every point only needs one
reachable projection. Other projections may be arbitrarily far. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Pass

open Set
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} {S : Set E} {L M m D K : ℝ} {U : E → E} {T : E → Set E}

theorem adjust_family (p : ι → Pass E) (s : Finset ι)
    (hk : 0 ≤ K) (hd : 0 ≤ D) (ht : ∀ x ∈ S, Convex ℝ (T x))
    (hu : ∀ x ∈ S, ∀ y ∈ S, Increment L m x y (U x) (U y))
    (hl : L ≤ M) (ha : ∀ i ∈ s, L ≤ (p i).slope ∧ (p i).slope ≤ M)
    (hw : ∀ i ∈ s, ∀ x ∈ S, ∀ y ∈ S, |(p i).weight y-(p i).weight x| ≤ K*‖y-x‖)
    (hf : ∀ i ∈ s, ∀ x ∈ S, (p i).feeds x (T x)) :
    ∃ (V : E → E) (d : E → ℝ),
      (∀ x ∈ S, ∀ y ∈ S, Bound M m K (budget p s D x y) x y (V x) (V y) (d x) (d y)) ∧
      (∀ x ∈ S, ‖V x-U x‖ ≤ d x-D) ∧
      ∀ i ∈ s, ∀ x ∈ S, (p i).reaches x (U x) D → V x ∈ T x := by
  induction s using Finset.induction_on_max_value (fun i => (p i).slope) generalizing M with
  | empty =>
    refine ⟨U,fun _ => D,fun x hx y hy => ?_,?_,by simp⟩
    · simpa only [budget,activePair,Finset.filter_empty,Finset.card_empty,pow_zero,one_mul] using
        Bound.initial (hu x hx y hy) hl hk hd
    simp
  | insert i s hi hm ih =>
    have hlow := (ha i (Finset.mem_insert_self _ _)).1
    have hupp := (ha i (Finset.mem_insert_self _ _)).2
    obtain ⟨V,d,hV,hd',hT⟩ := ih hlow
      (fun j hj => ⟨(ha j (Finset.mem_insert_of_mem hj)).1,hm j hj⟩)
      (fun j hj => hw j (Finset.mem_insert_of_mem hj))
      (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    refine ⟨fun x => (p i).trim x (d x) (V x),
      fun x => d x+(p i).allowance x (d x),fun x hx y hy => ?_,fun x hx => ?_,?_⟩
    · exact (hV x hx y hy).add_pass hi hupp (hw i (Finset.mem_insert_self _ _) x hx y hy)
    · exact (p i).trim_move (hV x hx x hx).left.1 (hd' x hx)
    intro j hj x hx hr
    have hp := hf i (Finset.mem_insert_self _ _) x hx
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact (p _).trim_hits hp hr (hd' x hx)
    exact (p i).trim_mem (ht x hx) (hV x hx x hx).left.1 hp (hT j hj x hx hr)

theorem adjust_overlap (p : ι → Pass E) (s : Finset ι)
    (hk : 0 ≤ K) (hd : 0 ≤ D) (ht : ∀ x ∈ S, Convex ℝ (T x))
    (hu : ∀ x ∈ S, ∀ y ∈ S, Increment L m x y (U x) (U y))
    (hl : L ≤ M) (ha : ∀ i ∈ s, L ≤ (p i).slope ∧ (p i).slope ≤ M)
    (hw : ∀ i ∈ s, ∀ x ∈ S, ∀ y ∈ S, |(p i).weight y-(p i).weight x| ≤ K*‖y-x‖)
    (hf : ∀ i ∈ s, ∀ x ∈ S, (p i).feeds x (T x))
    (hr : ∀ x ∈ S, ∃ i ∈ s, (p i).reaches x (U x) D)
    {N : ℕ} (hn : ∀ x ∈ S, ∀ y ∈ S, (activePair p s x y).card ≤ N) :
    ∃ V : E → E, (∀ x ∈ S, V x ∈ T x) ∧
      (∀ x ∈ S, ‖V x-U x‖ ≤ 3^N*D-D) ∧
      ∀ x ∈ S, ∀ y ∈ S, Increment M (m-3^N*D*K) x y (V x) (V y) := by
  obtain ⟨V,d,hV,hb,hc⟩ := adjust_family p s hk hd ht hu hl ha hw hf
  have hm (x) (hx : x ∈ S) (y) (hy : y ∈ S) : budget p s D x y ≤ 3^N*D :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3)
      (hn x hx y hy)) hd
  refine ⟨V,fun x hx => ?_,fun x hx => ?_,fun x hx y hy => ?_⟩
  · obtain ⟨i,hi,he⟩ := hr x hx
    exact hc _ hi _ hx he
  · exact (hb x hx).trans (sub_le_sub ((hV x hx x hx).left.2.trans (hm x hx x hx)) le_rfl)
  have hh := (hV x hx y hy).incr
  exact le_trans hh (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (sub_le_sub_left (mul_le_mul_of_nonneg_right (hm x hx y hy) hk) m) M)
      (norm_nonneg _))

end UniqueCFT.Rigidity.Velocity.Pass
end
