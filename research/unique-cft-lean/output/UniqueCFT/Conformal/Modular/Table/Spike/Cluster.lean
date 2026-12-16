module

public import UniqueCFT.Entropy.Pressure.Translation
public import UniqueCFT.Entropy.Pulse.Spread
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A finite set of distinct horizontal translates can be chosen with
all their orbit vectors arbitrarily close to a common vector. No
continuity of the horizontal translations is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Table.Spike

open Geometry.Wedge Entropy.Pressure Filter Set TopologicalSpace
open scoped Topology

theorem cluster {E : Type*} [MetricSpace E] [Nonempty E] [SeparableSpace E]
    (u : ℝ → E) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : E, {t : ℝ | dist (u t) x < ε}.Infinite := by
  by_contra! he
  apply not_countable_univ (α := ℝ)
  apply (countable_iUnion fun i : ℕ => (he (denseSeq E i)).countable).mono
  intro t _
  obtain ⟨i,hi⟩ := (denseRange_denseSeq E).exists_dist_lt (u t) hε
  exact mem_iUnion.mpr ⟨i,hi⟩

variable {f : ℕ → Profile} {w : ℕ → ℝ} {B : ℝ}

/-- Shrinking positive changes, uniformly bounded in height. -/
structure Narrow (f : ℕ → Profile) (w : ℕ → ℝ) (B : ℝ) : Prop where
  direction : ∀ n, Direction (f n)
  upper : ∀ n x, f n x ≤ B
  supported : ∀ n x, f n x ≠ 0 → |x| ≤ w n
  small : Tendsto w atTop (𝓝 0)

namespace Narrow

variable (p : Narrow f w B)
include p

theorem nonneg : 0 ≤ B := (p.direction 0).nonneg 0 |>.trans (p.upper 0 0)

theorem copies (t : Finset ℝ) :
    ∀ᶠ n in atTop, (∑ a ∈ t, translate a (f n)) ≤ const B := by
  classical
  have he : ∀ᶠ n in atTop, ∀ a ∈ t, ∀ b ∈ t, a ≠ b → 2 * w n < |a-b| := by
    refine (eventually_all_finset t).mpr fun a ha => ?_
    refine (eventually_all_finset t).mpr fun b hb => ?_
    by_cases h : a = b
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    have ht : Tendsto (fun n => 2 * w n) atTop (𝓝 0) := by simpa using p.small.const_mul 2
    exact (ht.eventually_lt_const (abs_pos.mpr (sub_ne_zero.mpr h))).mono fun _ he _ => he
  filter_upwards [he] with n hn
  intro x
  rw [Finset.sum_apply]
  by_cases h : ∀ a ∈ t, translate a (f n) x = 0
  · rw [Finset.sum_eq_zero h]
    exact p.nonneg
  push Not at h
  obtain ⟨a,ha,hx⟩ := h
  rw [Finset.sum_eq_single_of_mem a ha]
  · exact p.upper n (a+x)
  intro b hb hne
  by_contra hy
  have ha' := abs_le.mp (p.supported n (a+x) hx)
  have hb' := abs_le.mp (p.supported n (b+x) hy)
  exact not_le.mpr (hn _ ha _ hb hne.symm)
    (abs_le.mpr ⟨by linarith only [ha',hb'],by linarith only [ha',hb']⟩)

end Narrow
end UniqueCFT.Modular.Table.Spike
end
