module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitCompress
import Mathlib.Algebra.BigOperators.Field

/-! A second positive decomposition equalizes an arbitrary finite
collection of statistics. Each new row receives the same proportion
of every statistic as its share of a chosen reference mass. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical

variable {ι Y : Type*} [Fintype ι] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def share (c r : ι → ℝ) := (∑ j, r j * c j) / ∑ j, c j

theorem share_nonneg {c r : ι → ℝ} (hc : ∀ j, 0 ≤ c j) (hr : ∀ j, 0 ≤ r j) :
    0 ≤ share c r :=
  div_nonneg (sum_nonneg fun j _ => mul_nonneg (hr j) (hc j)) (sum_nonneg fun j _ => hc j)

theorem share_sum {κ : Type*} [Fintype κ] {c : ι → ℝ} {r : κ → ι → ℝ}
    (hc : 0 < ∑ j, c j) (hr : ∀ j, ∑ t, r t j = 1) :
    ∑ t, share c (r t) = 1 := by
  simp only [share,← sum_div]
  rw [sum_comm]
  simp only [← sum_mul,hr,one_mul,div_self hc.ne']

theorem share_cost (c r : ι → ℝ) (hc : 0 < ∑ j, c j) :
    ∑ j, r j * c j = share c r * ∑ j, c j :=
  (div_mul_cancel₀ _ hc.ne').symm

private def centered (G : ι → Y) (c : ι → ℝ) (j : ι) :=
  G j - (c j / ∑ i, c i) • ∑ i, G i

private theorem net_centered (G : ι → Y) (c r : ι → ℝ) :
    net (centered G c) r = net G r - share c r • ∑ i, G i := by
  simp only [net,centered,smul_sub,sum_sub_distrib,smul_smul,← mul_div_assoc,
    ← sum_smul,← sum_div,share]

theorem Sparse.balance {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (hs : Sparse Y) :
    ∃ N : ℕ, ∀ {ι : Type} [Fintype ι] (G : ι → Y) (c : ι → ℝ),
      (∀ i, 0 ≤ c i) → 0 < ∑ i, c i →
      ∃ (m : ℕ) (r : Fin m → ι → ℝ),
        (∀ t i, 0 ≤ r t i) ∧ (∀ i, ∑ t, r t i = 1) ∧ (∀ t, size (r t) ≤ N) ∧
        (∀ t, 0 ≤ share c (r t)) ∧ (∑ t, share c (r t)) = 1 ∧
        ∀ t, net G (r t) = share c (r t) • ∑ i, G i := by
  obtain ⟨N,C,hC,h⟩ := hs
  refine ⟨N,?_⟩
  intro ι _ G c hc hp
  have hz : net (centered G c) 1 = 0 := by
    rw [net_centered]
    simp only [net,share,Pi.one_apply,one_smul,one_mul,div_self hp.ne',sub_self]
  obtain ⟨m,r,hr,h1,hm,he,_⟩ := h 0 0 (fun _ => 0) (centered G c) 1
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => zero_le_one) hz
  refine ⟨m,r,hr,h1,hm,fun t => share_nonneg hc (hr t),share_sum hp h1,?_⟩
  intro t
  exact sub_eq_zero.mp ((net_centered G c (r t)).symm.trans (he t))

end UniqueCFT.Rigidity.Velocity.Circuit
end
