module

public import IsingI.Marked.Finite

/-! Marked box comparison in the critical lattice coordinates. The estimate
already holds in every finite box containing all fixed observations. -/

@[expose] public section
noncomputable section
namespace IsingI.BoxHit

open Filter ConstructiveQFT.Model.Ising3D.ScalingLimit
open Grid RandomCurrent

variable {ν : CriticalState} {r b L : ℕ} {A D C : ℝ}

theorem window_subset_side (hr : 0 < r) (hL : 4 * b + 1 ≤ L) {s : ℕ} (hs : L * r ≤ s)
    {i : Fin 3} {x : Site} (hx : (s : ℤ) ≤ 4 * x i) (n : ℕ) :
    window n x (b * r) ⊆ (foldedBox n i).side := by
  have hl := (Nat.mul_le_mul_right r hL).trans hs
  rw [add_mul, one_mul, mul_assoc] at hl
  apply inside_subset_side
  intro y hy
  have hc := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (mem_translate.mp hy) i)
  simp only [Pi.sub_apply] at hc
  omega

/-- In a fixed free box the constants for the intact and damaged
contributions are kept separate. -/
theorem marked_box (hr : 0 < r) (hL : 4 * b + 1 ≤ L) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hgood : GoodFold ν r b L A) (hrough : RoughFold ν r L D) (hbuffer : BufferHit ν r b L C)
    {s : ℕ} (hs : 0 < s) (hsl : L * r ≤ s) {i : Fin 3} {x : Site} (hx : (s : ℤ) ≤ 4 * x i)
    {P : Finset Site} (hp : ∀ w ∈ P, 0 < w i ∧ L * r ≤ latticeRadius (w - x))
    (n : ℕ) (hxn : x ∈ box n) (hPn : P ⊆ box n) (hWn : translate x (box r) ⊆ box n)
    (hBn : translate x (box (b * r)) ⊆ box n) :
    attached n i (fun A => if ¬ Disjoint A (translate x (box r)) ∧ Disjoint A P
      then 1 else 0) ≤
      A / density ν r * attached n i (fun A => if x ∈ A ∧ Disjoint A P then 1 else 0) +
      D * C * (density ν s / density ν r) *
        (∑ w ∈ P, spinCorrelation ν (w - x) ^ 2 / density ν r) := by
  let M := foldedBox n i
  let a : ↥(box n) := ⟨x, hxn⟩
  have ha : a ∈ M.side := foldedBox_mem_side.mpr (show 0 < x i by omega)
  have hB := window_subset_side hr hL hsl hx n
  have hP : inside (box n) P ⊆ M.side := inside_subset_side n (fun w hw => (hp w hw).1)
  have he (S : Finset ↥(box n)) : x ∈ S.map (Function.Embedding.subtype _) ↔ a ∈ S :=
    Finset.mem_map' _ (a := a)
  have hβ := mul_nonneg hD (div_nonneg (density_pos ν hs).le (density_pos ν hr).le)
  have h := marked_finite M hP ha hB (div_nonneg hA (density_pos ν hr).le) hβ
    (hgood s hs hsl i x hx n hxn hBn) (hrough s hs hsl i x hx n hxn hWn)
  have hu : (∑ w ∈ inside (box n) P, ordinaryHit M.full M.side w (window n x (b * r))) ≤
      C * (∑ w ∈ P, spinCorrelation ν (w - x) ^ 2 / density ν r) := by
    rw [← sum_inside hPn (fun w => spinCorrelation ν (w - x) ^ 2 / density ν r),
      Finset.mul_sum]
    exact Finset.sum_le_sum fun w hw =>
      hbuffer n i x hxn hBn hB w (hP hw) (hp _ (mem_inside.mp hw)).2
  have h' := h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu hβ))
  rw [show D * C * (density ν s / density ν r) *
      (∑ w ∈ P, spinCorrelation ν (w - x) ^ 2 / density ν r) =
      D * (density ν s / density ν r) *
        (C * ∑ w ∈ P, spinCorrelation ν (w - x) ^ 2 / density ν r) by ring]
  simpa only [attached, he, disjoint_map_inside, FoldedGraph.pinAvoid, M, window] using! h'

/-- Equation (20). No convergence of random domains is needed. -/
theorem markedBound_of_finite (hr : 0 < r) (hL : 4 * b + 1 ≤ L)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hgood : GoodFold ν r b L A) (hrough : RoughFold ν r L D) (hbuffer : BufferHit ν r b L C) :
    MarkedBound ν r L (A + D * C) := by
  intro s hs hsl i x hx P hp ε hε
  filter_upwards [eventually_subset_box {x}, eventually_subset_box P,
    eventually_subset_box (translate x (box r)), eventually_subset_box (translate x (box (b * r)))]
    with n hxn hPn hWn hBn
  refine (marked_box hr hL hA hD hgood hrough hbuffer hs hsl hx hp n
    (Finset.singleton_subset_iff.mp hxn) hPn hWn hBn).trans ?_
  refine le_add_of_le_of_nonneg (add_le_add ?_ ?_) hε.le
  · refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right (mul_nonneg hD hC)) (density_pos ν hr).le) ?_
    exact attached_nonneg fun _ => by split <;> norm_num
  · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hA) (div_nonneg (density_pos ν hs).le (density_pos ν hr).le)) ?_
    exact Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (density_pos ν hr).le

end IsingI.BoxHit
end
