module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitAxisPair
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitAxisTag

/-! All projected cuts can be preserved at once if each atom outside a
fixed list carries charge along at most one axis. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

private theorem cut_split (z : ι → ℕ) (v : ι → ℝ) {u : κ → ι → ℝ} {t : τ → κ → ℝ}
    (ht : ∀ j i, 0 ≤ t j i) (he : ∀ i, ∑ j, t j i = 1) (k : ℕ) :
    (∑ j, |flow z v (combine u (t j)) k|) ≤ ∑ i, |flow z v (u i) k| := by
  refine le_trans (b := ∑ j, ∑ i, t j i * |flow z v (u i) k|) ?_ ?_
  · refine sum_le_sum fun j _ => ?_
    rw [combine,flow_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [flow_smul,smul_eq_mul,abs_mul,abs_of_nonneg (ht _ _)]
  rw [sum_comm]
  simp only [← sum_mul,he,one_mul,le_refl]

theorem axis_scalar (R : Type) [Fintype R] (q : ℕ) :
    ∃ N : ℕ, ∀ {ι : Type} [Fintype ι] (z : ι → ℕ) (v : R → ι → ℝ)
      (σ : ι → R) (a : Fin q → ι), (∀ r, net (v r) 1 = 0) →
      (∀ r i, v r i ≠ 0 → r = σ i ∨ i ∈ Set.range a) →
      ∃ (m : ℕ) (w : Fin m → ι → ℝ),
        (∀ j i, 0 ≤ w j i) ∧ (∀ i, ∑ j, w j i = 1) ∧ (∀ j, size (w j) ≤ N) ∧
        (∀ r j, net (v r) (w j) = 0) ∧
        ∀ r k, ∑ j, |flow z (v r) (w j) k| ≤ |flow z (v r) 1 k| := by
  obtain ⟨N,hN⟩ := axis_sync R q
  refine ⟨N,?_⟩
  intro ι _ z v σ a hn he
  choose u hu hs hm hz hc using (fun r => axis_pairs z (hn r))
  obtain ⟨m,w,t,hw,h1,hsize,ht,hl,hmatch⟩ := hN u σ a hu hs hm
  have h (r j i) : w j i • v r i = combine (u r) (t r j) i • v r i := by
    by_cases h : v r i = 0
    · rw [h,smul_zero,smul_zero]
    rw [hmatch r j i (he r i h)]
  refine ⟨m,w,hw,h1,hsize,?_,?_⟩
  · intro r j
    have hg : net (v r) (w j) = net (v r) (combine (u r) (t r j)) :=
      sum_congr rfl fun i _ => h r j i
    rw [hg,net_combine]
    unfold net at hz ⊢
    simp only [hz,smul_zero,sum_const_zero]
  intro r k
  have hg (j) : flow z (v r) (w j) k = flow z (v r) (combine (u r) (t r j)) k :=
    sum_congr rfl fun i _ => by rw [h r j i]
  simp only [hg]
  exact (cut_split z (v r) (ht r) (hl r) k).trans (hc r k)

end UniqueCFT.Rigidity.Velocity.Circuit
end
