module

public import UniqueCFT.Selection.ChartMemory
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Tactic.Positivity

/-! Passing a common energy inequality from finitely many scalar
readings to a table, and then to a Lipschitz function of that table.
The gain and slope constants are unchanged; only the speed changes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open Filter
open scoped Topology

variable {A X Z W : Type*} [MetricSpace X] [MetricSpace Z] [MetricSpace W]
    {g : ChartGrid A} {Y : ℝ → X} {U : Set X} {d : PowerControl}
    {E : A → ℕ → ℝ} {z : A → ℕ → Z} {w : A → ℕ → W}

/-- Rescale the observation metric without weakening the energy gain. -/
def PowerControl.stretch (d : PowerControl) (K : ℝ) (hk : 0 ≤ K) : PowerControl :=
  { d with c := K * d.c, speed := mul_nonneg hk d.speed }

namespace HasPowerBudget

omit [MetricSpace X] in
theorem post (h : HasPowerBudget g Y U d E z) {K : ℝ} (hk : 0 ≤ K)
    (hl : ∀ i n, dist (w i n) (w i (n+1)) ≤ K * dist (z i n) (z i (n+1))) :
    HasPowerBudget g Y U (d.stretch K hk) E w := by
  obtain ⟨loss, T, m, ht, hb⟩ := h
  refine ⟨fun t => K * loss t, T, m, by simpa using ht.const_mul K, ?_⟩
  intro i l k hi hm hlk hc
  obtain ⟨v, r, hv, hr⟩ := hb i l k hi hm hlk hc
  refine ⟨v, fun n => K * r n, fun n hn => ⟨(hv n hn).1, ?_⟩, ?_⟩
  · refine (hl i n).trans ((mul_le_mul_of_nonneg_left (hv n hn).2 hk).trans_eq ?_)
    rw [mul_add, ← mul_assoc, abs_mul, abs_of_nonneg hk]
    rfl
  · simp only [abs_mul, abs_of_nonneg hk, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hr hk

omit [MetricSpace X] in
/-- At each step take a largest speed witness. That witness already
satisfies the energy inequalities at both endpoints. The total loss is
bounded by the sum of the finitely many coordinate losses. -/
theorem pi {I : Type*} [Fintype I] [Nonempty I] {z : A → ℕ → I → ℝ}
    (h : ∀ j, HasPowerBudget g Y U d E (fun i n => z i n j)) :
    HasPowerBudget g Y U d E z := by
  classical
  choose loss T m ht hb using h
  let L := fun t => ∑ j, loss j t
  refine ⟨L, Finset.univ.sup' Finset.univ_nonempty T, Finset.univ.sup m, ?_, ?_⟩
  · simpa only [L, Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
      (fun j _ => ht j)
  intro i l k hi hm hlk hc
  choose v r he hr using fun j => hb j i l k
    ((Finset.le_sup' T (Finset.mem_univ j)).trans hi)
    ((Finset.le_sup (f := m) (Finset.mem_univ j)).trans hm) hlk hc
  choose j _ hj using fun n => Finset.exists_max_image Finset.univ
    (fun a => v a n) Finset.univ_nonempty
  let R := fun n => ∑ a, |r a n|
  have hp (n) : 0 ≤ R n := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨fun n => v (j n) n, R, ?_, ?_⟩
  · intro n hn
    have hs := (he (j n) n hn).1
    refine ⟨hs, (dist_pi_le_iff (add_nonneg (mul_nonneg d.speed hs.1) (abs_nonneg _))).mpr ?_⟩
    intro a
    refine (he a n hn).2.trans (add_le_add
      (mul_le_mul_of_nonneg_left (hj n a (Finset.mem_univ a)) d.speed) ?_)
    rw [abs_of_nonneg (hp n)]
    exact Finset.single_le_sum (f := fun b => |r b n|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ a)
  · simp only [abs_of_nonneg (hp _)]
    unfold R L
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun a _ => hr a

end HasPowerBudget
end UniqueCFT.Selection
end
