module

public import IsingI.Shape.Basic

/-! The nearest-pair ordering acts on the labels, so coincident sites
and ties between distances require no generic-position assumption. -/

@[expose] public section
noncomputable section
namespace IsingI.Shape

open ConstructiveQFT.Model.Ising3D.ScalingLimit

private theorem corr_symmetric (ν : CriticalState) (x y : Site) :
    spinCorrelation ν (y - x) = spinCorrelation ν (x - y) := by
  rw [← ν.correlate, ← ν.correlate]
  simp_rw [mul_comm (spinValue _ x)]

/-- The same pairing symmetry applies to the sum and to the minimum. -/
private def combine (op : ℝ → ℝ → ℝ) (K : Site → Site → ℝ) (z : Fin 4 → Site) : ℝ :=
  op (K (z 0) (z 1) * K (z 2) (z 3))
    (op (K (z 0) (z 2) * K (z 1) (z 3)) (K (z 0) (z 3) * K (z 1) (z 2)))

private theorem combine_swap (op : ℝ → ℝ → ℝ) (hc : ∀ a b, op a b = op b a)
    (ha : ∀ a b c, op (op a b) c = op a (op b c))
    (K : Site → Site → ℝ) (hs : ∀ x y, K x y = K y x)
    (z : Fin 4 → Site) (i j : Fin 4) :
    combine op K (z ∘ Equiv.swap i j) = combine op K z := by
  have hl (a b c : ℝ) : op a (op b c) = op b (op a c) := by
    rw [← ha, hc a b, ha]
  let F (a b c d : Fin 4) := op (K (z a) (z b) * K (z c) (z d))
    (op (K (z a) (z c) * K (z b) (z d)) (K (z a) (z d) * K (z b) (z c)))
  have h : F 1 0 2 3 = F 0 1 2 3 ∧ F 2 1 0 3 = F 0 1 2 3 ∧ F 3 1 2 0 = F 0 1 2 3 ∧
      F 0 2 1 3 = F 0 1 2 3 ∧ F 0 3 2 1 = F 0 1 2 3 ∧ F 0 1 3 2 = F 0 1 2 3 := by
    simp only [F, hs, mul_comm, hc, hl, ha, and_self]
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := h
  fin_cases i <;> fin_cases j <;> first
    | rfl | exact h01 | exact h02 | exact h03 | exact h12 | exact h13 | exact h23

private theorem combine_perm (op : ℝ → ℝ → ℝ) (hc : ∀ a b, op a b = op b a)
    (ha : ∀ a b c, op (op a b) c = op a (op b c))
    (K : Site → Site → ℝ) (hs : ∀ x y, K x y = K y x)
    (z : Fin 4 → Site) (p : Equiv.Perm (Fin 4)) :
    combine op K (z ∘ p) = combine op K z := by
  induction p using Equiv.Perm.swap_induction_on' with
  | one => rfl
  | mul_swap p i j _ ih => exact (combine_swap op hc ha K hs (z ∘ p) i j).trans ih

theorem minPair_perm (ν : CriticalState) (z : Fin 4 → Site) (p : Equiv.Perm (Fin 4)) :
    minPair ν (z ∘ p) = minPair ν z :=
  combine_perm min min_comm min_assoc (fun x y => spinCorrelation ν (y - x))
    (corr_symmetric ν) z p

theorem spinDeficit_perm (ν : CriticalState) (z : Fin 4 → Site) (p : Equiv.Perm (Fin 4)) :
    spinDeficit ν (z ∘ p) = spinDeficit ν z := by
  have hp (σ : SpinConfiguration) :
      (∏ i, spinValue σ ((z ∘ p) i)) = ∏ i, spinValue σ (z i) :=
    Equiv.prod_comp p (fun i => spinValue σ (z i))
  simp only [spinDeficit, hp, add_assoc]
  exact congrArg (· - _) (combine_perm (· + ·) add_comm add_assoc
    (fun x y => spinCorrelation ν (y - x)) (corr_symmetric ν) z p)

/-- A pair of distinct labels can be moved to the first two slots even
when their corresponding sites are identical. -/
private theorem pair_perm (i j : Fin 4) (hij : i ≠ j) :
    ∃ p : Equiv.Perm (Fin 4), p 0 = i ∧ p 1 = j := by
  let q := Equiv.swap 0 i
  have hq : 0 ≠ q j := by
    intro he
    exact hij (q.injective ((Equiv.swap_apply_right 0 i).trans he))
  refine ⟨q * Equiv.swap 1 (q j), ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide) hq]
    exact Equiv.swap_apply_left 0 i
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_self _ _ _

private theorem order_of_min (z : Fin 4 → Site)
    (h : ∀ i j : Fin 4, i ≠ j →
      latticeRadius (z 1 - z 0) ≤ latticeRadius (z j - z i)) :
    ∃ p : Equiv.Perm (Fin 4), Ordered (z ∘ p) := by
  rcases le_total (latticeRadius (z 2 - z 0)) (latticeRadius (z 3 - z 0)) with hle | hle
  · exact ⟨1, h 0 2 (by decide), hle, h 1 3 (by decide)⟩
  · refine ⟨Equiv.swap 2 3, ?_⟩
    simpa [Ordered, Equiv.swap_apply_def] using
      And.intro (h 0 3 (by decide)) (And.intro hle (h 1 2 (by decide)))

/-- Minimize the first distance over permutations of the labels, then
place the closer of the two remaining labels in the third slot. -/
theorem exists_ordered (ν : CriticalState) (z : Fin 4 → Site) :
    ∃ y : Fin 4 → Site, Ordered y ∧ spinDeficit ν y = spinDeficit ν z ∧
      minPair ν y = minPair ν z := by
  obtain ⟨p, _, hp⟩ := Finset.exists_min_image Finset.univ
    (fun p : Equiv.Perm (Fin 4) => latticeRadius (z (p 1) - z (p 0)))
    Finset.univ_nonempty
  have hm (i j : Fin 4) (hij : i ≠ j) :
      latticeRadius ((z ∘ p) 1 - (z ∘ p) 0) ≤ latticeRadius ((z ∘ p) j - (z ∘ p) i) := by
    obtain ⟨q, h₀, h₁⟩ := pair_perm (p i) (p j) (p.injective.ne hij)
    simpa only [Function.comp_apply, h₀, h₁] using hp q (Finset.mem_univ _)
  obtain ⟨q, hq⟩ := order_of_min (z ∘ p) hm
  exact ⟨(z ∘ p) ∘ q, hq, spinDeficit_perm ν z (p * q), minPair_perm ν z (p * q)⟩

private theorem repeat_first (ν : CriticalState) (z : Fin 4 → Site) (h : z 0 = z 1) :
    spinDeficit ν z = 2 * minPair ν z := by
  have hprod (σ : SpinConfiguration) :
      (∏ i, spinValue σ (z i)) = spinValue σ (z 2) * spinValue σ (z 3) := by
    have hs : spinValue σ (z 1) * spinValue σ (z 1) = 1 := by
      cases he : σ (z 1) <;> simp [spinValue, he]
    rw [Fin.prod_univ_four, h, hs, one_mul]
  have heq : spinDeficit ν z = 2 *
      (spinCorrelation ν (z 2 - z 0) * spinCorrelation ν (z 3 - z 1)) := by
    simp only [spinDeficit, hprod, ν.correlate, h, sub_self, spinCorrelation_zero]
    ring
  refine le_antisymm (spinDeficit_le_minPair ν z) ?_
  rw [heq]
  exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)

/-- At any repeated site the Ising spin square is one. The upper bound by
twice the minimum pairing product is therefore exact. -/
theorem spinDeficit_eq_of_repeat (ν : CriticalState) (z : Fin 4 → Site)
    (h : ¬ Function.Injective z) : spinDeficit ν z = 2 * minPair ν z := by
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i, j, he, hij⟩ := h
  obtain ⟨p, h₀, h₁⟩ := pair_perm i j hij
  rw [← spinDeficit_perm ν z p, ← minPair_perm ν z p]
  exact repeat_first ν (z ∘ p) (by simpa only [Function.comp_apply, h₀, h₁] using he)

end IsingI.Shape
end
