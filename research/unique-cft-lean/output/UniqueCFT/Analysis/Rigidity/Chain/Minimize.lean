module

public import UniqueCFT.Analysis.Rigidity.Chain.Charge
import Mathlib.Tactic.Linarith

/-! On the compact space of paths of a specified finite length,
the excess of work over the proposed charge attains its maximum.
A strict improvement at every positive excess rules out all violations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {v : E → ℝ} {ω : Form E} {C : ℝ} {σ : ℝ → ℝ}

private def paths (S : Set E) := {p : ℕ → E | ∀ i, p i ∈ S}

private def cap (n : ℕ) (p : ℕ → E) := fun i => p (min i n)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem cap_sum (f : E → E → ℝ) (n : ℕ) (p : ℕ → E) :
    (∑ i ∈ Finset.range n, f (cap n p i) (cap n p (i+1))) =
    ∑ i ∈ Finset.range n, f (p i) (p (i+1)) := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have hh := Finset.mem_range.mp hi
  rw [cap,cap,min_eq_left hh.le,min_eq_left (show i+1 ≤ n from hh)]

private theorem continuous_excess (hv : ContinuousOn v S) (hw : ContinuousOn ω S)
    (hσ : Continuous σ) (C : ℝ) (n : ℕ) :
    ContinuousOn (fun p => |work ω p n|-C*charge v σ p n) (paths S) := by
  have hp (i : ℕ) : ContinuousOn (fun p : ℕ → E => p i) (paths S) :=
    (continuous_apply i).continuousOn
  have hω (i : ℕ) : ContinuousOn (fun p : ℕ → E => ω (p i)) (paths S) :=
    hw.comp (hp i) (fun _ h => h _)
  have hz (i : ℕ) : ContinuousOn (fun p : ℕ → E => v (p i)) (paths S) :=
    hv.comp (hp i) (fun _ h => h _)
  have hw' : ContinuousOn (fun p => work ω p n) (paths S) := by
    unfold work
    apply continuousOn_finsetSum
    intro i _
    have hd := (hp (i+1)).sub (hp i)
    exact (((hω i).clm_apply hd).add ((hω (i+1)).clm_apply hd)).div_const 2
  refine hw'.abs.sub (continuousOn_const.mul ?_)
  unfold charge
  apply continuousOn_finsetSum
  intro i _
  have hd := ((hp (i+1)).sub (hp i)).norm
  exact (((hp i).norm.add (hp (i+1)).norm).mul
    (((hz i).add (hz (i+1))).add (hσ.comp_continuousOn hd))).mul hd

theorem maximal_excess (hs : IsCompact S) (hv : ContinuousOn v S) (hw : ContinuousOn ω S)
    (hσ : Continuous σ) (C : ℝ) (n : ℕ) (p : ℕ → E)
    (hp : ∀ i ≤ n, p i ∈ S) (h₀ : v (p 0) = 0) (hn : v (p n) = 0) :
    ∃ q : ℕ → E, (∀ i ≤ n, q i ∈ S) ∧ v (q 0) = 0 ∧ v (q n) = 0 ∧
      ∀ u : ℕ → E, (∀ i ≤ n, u i ∈ S) → v (u 0) = 0 → v (u n) = 0 →
        |work ω u n|-C*charge v σ u n ≤ |work ω q n|-C*charge v σ q n := by
  let T := {u ∈ paths S | v (u 0) = 0}
  let U := {u ∈ T | v (u n) = 0}
  have hK : IsCompact (paths S) := isCompact_pi_infinite (fun _ => hs)
  have hz (i : ℕ) : ContinuousOn (fun p : ℕ → E => v (p i)) (paths S) :=
    hv.comp (continuous_apply i).continuousOn (fun _ h => h _)
  have hT : IsClosed T := hK.isClosed.isClosed_eq (hz 0) continuousOn_const
  have hU : IsClosed U := hT.isClosed_eq ((hz n).mono fun _ h => h.1) continuousOn_const
  have hu : U ⊆ paths S := fun _ h => h.1.1
  have hc (u : ℕ → E) (hm : ∀ i ≤ n, u i ∈ S) (ha : v (u 0) = 0)
      (hb : v (u n) = 0) : cap n u ∈ U :=
    ⟨⟨fun i => hm _ (min_le_right i n),by simp [cap,ha]⟩,by simp [cap,hb]⟩
  obtain ⟨q,⟨⟨hq,ha⟩,hb⟩,hmax⟩ := (hK.of_isClosed_subset hU hu).exists_isMaxOn
    ⟨cap n p,hc p hp h₀ hn⟩ ((continuous_excess hv hw hσ C n).mono hu)
  refine ⟨q,fun i _ => hq i,ha,hb,fun u hm h₁ h₂ => ?_⟩
  have ht := hmax (hc u hm h₁ h₂)
  simpa only [Set.mem_ofPred_eq,work,charge,cap_sum] using ht

theorem Bound.of_descent (hs : IsCompact S) (hv : ContinuousOn v S) (hw : ContinuousOn ω S)
    (hσ : Continuous σ)
    (h : ∀ (n : ℕ) (p : ℕ → E), (∀ i ≤ n, p i ∈ S) → v (p 0) = 0 → v (p n) = 0 →
      C*charge v σ p n < |work ω p n| →
      ∃ q : ℕ → E, (∀ i ≤ n, q i ∈ S) ∧ v (q 0) = 0 ∧ v (q n) = 0 ∧
        |work ω p n|-C*charge v σ p n < |work ω q n|-C*charge v σ q n) :
    Bound S v ω C σ := by
  intro n p hp h₀ hn
  obtain ⟨q,hq,ha,hb,hu⟩ := maximal_excess hs hv hw hσ C n p hp h₀ hn
  have he : |work ω q n| ≤ C*charge v σ q n := by
    by_contra! ht
    obtain ⟨u,hm,h₁,h₂,hl⟩ := h n q hq ha hb ht
    exact hl.not_ge (hu _ hm h₁ h₂)
  exact sub_nonpos.mp ((hu _ hp h₀ hn).trans (sub_nonpos.mpr he))

end UniqueCFT.Rigidity.Chain
end
