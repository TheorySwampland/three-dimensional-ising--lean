module

public import UniqueCFT.Analysis.Rigidity.Chain.Charge

/-! On the compact space of paths of a specified finite length,
the excess of work over a continuous edge expense attains its maximum.
A strict improvement at every positive excess rules out all violations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {v : E → ℝ} {ω : Form E} {price : E → E → ℝ}

def expense (price : E → E → ℝ) (p : ℕ → E) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, price (p i) (p (i+1))

private def paths (S : Set E) := {p : ℕ → E | ∀ i, p i ∈ S}

private def cap (n : ℕ) (p : ℕ → E) := fun i => p (min i n)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem cap_sum (f : E → E → ℝ) (n : ℕ) (p : ℕ → E) :
    (∑ i ∈ Finset.range n, f (cap n p i) (cap n p (i+1))) =
    ∑ i ∈ Finset.range n, f (p i) (p (i+1)) := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have hh := Finset.mem_range.mp hi
  rw [cap,cap,min_eq_left hh.le,min_eq_left (show i+1 ≤ n from hh)]

private theorem continuous_excess (hw : ContinuousOn ω S)
    (hc : ContinuousOn (Function.uncurry price) (S ×ˢ S)) (n : ℕ) :
    ContinuousOn (fun p => |work ω p n|-expense price p n) (paths S) := by
  have hp (i : ℕ) : ContinuousOn (fun p : ℕ → E => p i) (paths S) :=
    (continuous_apply i).continuousOn
  have hω (i : ℕ) : ContinuousOn (fun p : ℕ → E => ω (p i)) (paths S) :=
    hw.comp (hp i) (fun _ h => h _)
  have hw' : ContinuousOn (fun p => work ω p n) (paths S) := by
    unfold work
    apply continuousOn_finsetSum
    intro i _
    have hd := (hp (i+1)).sub (hp i)
    exact (((hω i).clm_apply hd).add ((hω (i+1)).clm_apply hd)).div_const 2
  refine hw'.abs.sub ?_
  unfold expense
  apply continuousOn_finsetSum
  intro i _
  exact hc.comp ((hp i).prodMk (hp (i+1))) (fun _ h => ⟨h _,h _⟩)

theorem maximal_cost (hs : IsCompact S) (hv : ContinuousOn v S) (hw : ContinuousOn ω S)
    (hc : ContinuousOn (Function.uncurry price) (S ×ˢ S)) (n : ℕ) (p : ℕ → E)
    (hp : ∀ i ≤ n, p i ∈ S) (h₀ : v (p 0) = 0) (hn : v (p n) = 0) :
    ∃ q : ℕ → E, (∀ i ≤ n, q i ∈ S) ∧ v (q 0) = 0 ∧ v (q n) = 0 ∧
      ∀ u : ℕ → E, (∀ i ≤ n, u i ∈ S) → v (u 0) = 0 → v (u n) = 0 →
        |work ω u n|-expense price u n ≤ |work ω q n|-expense price q n := by
  let T := {u ∈ paths S | v (u 0) = 0}
  let U := {u ∈ T | v (u n) = 0}
  have hK : IsCompact (paths S) := isCompact_pi_infinite (fun _ => hs)
  have hz (i : ℕ) : ContinuousOn (fun p : ℕ → E => v (p i)) (paths S) :=
    hv.comp (continuous_apply i).continuousOn (fun _ h => h _)
  have hT : IsClosed T := hK.isClosed.isClosed_eq (hz 0) continuousOn_const
  have hU : IsClosed U := hT.isClosed_eq ((hz n).mono fun _ h => h.1) continuousOn_const
  have hu : U ⊆ paths S := fun _ h => h.1.1
  have cap_mem (u : ℕ → E) (hm : ∀ i ≤ n, u i ∈ S) (ha : v (u 0) = 0)
      (hb : v (u n) = 0) : cap n u ∈ U :=
    ⟨⟨fun i => hm _ (min_le_right i n),by simp [cap,ha]⟩,by simp [cap,hb]⟩
  obtain ⟨q,⟨⟨hq,ha⟩,hb⟩,hmax⟩ := (hK.of_isClosed_subset hU hu).exists_isMaxOn
    ⟨cap n p,cap_mem p hp h₀ hn⟩ ((continuous_excess hw hc n).mono hu)
  refine ⟨q,fun i _ => hq i,ha,hb,fun u hm h₁ h₂ => ?_⟩
  have ht := hmax (cap_mem u hm h₁ h₂)
  simpa only [Set.mem_ofPred_eq,work,expense,cap_sum] using ht

theorem bound_of_decrease (hs : IsCompact S) (hv : ContinuousOn v S) (hw : ContinuousOn ω S)
    (hp : ContinuousOn (Function.uncurry price) (S ×ˢ S))
    (h : ∀ (n : ℕ) (p : ℕ → E), (∀ i ≤ n, p i ∈ S) → v (p 0) = 0 → v (p n) = 0 →
      expense price p n < |work ω p n| →
      ∃ q : ℕ → E, (∀ i ≤ n, q i ∈ S) ∧ v (q 0) = 0 ∧ v (q n) = 0 ∧
        |work ω p n|-expense price p n < |work ω q n|-expense price q n) :
    ∀ (n : ℕ) (p : ℕ → E), (∀ i ≤ n, p i ∈ S) → v (p 0) = 0 → v (p n) = 0 →
      |work ω p n| ≤ expense price p n := by
  intro n p hS h₀ hn
  obtain ⟨q,hq,ha,hb,hu⟩ := maximal_cost hs hv hw hp n p hS h₀ hn
  have he : |work ω q n| ≤ expense price q n := by
    by_contra! ht
    obtain ⟨u,hm,h₁,h₂,hl⟩ := h n q hq ha hb ht
    exact hl.not_ge (hu _ hm h₁ h₂)
  exact sub_nonpos.mp ((hu _ hS h₀ hn).trans (sub_nonpos.mpr he))

end UniqueCFT.Rigidity.Chain
end
