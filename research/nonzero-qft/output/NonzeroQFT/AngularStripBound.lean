module

public import Mathlib.Analysis.Complex.Periodic

/-! A common growth constant for vertical strips of a real-periodic complex function. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- A finite cover of one real period makes the local angular growth bound
uniform over the whole complex plane. -/
theorem exists_uniform_angular_bound_of_periodic {G : ℂ → ℂ} {T : ℝ}
    (hT : 0 < T) (hp : Function.Periodic G (T : ℂ))
    (hlocal : ∀ t : ℝ, ∃ r > 0, ∃ C ≥ 0, ∀ z : ℂ, |z.re - t| < r →
      ‖G z‖ ≤ C * (1 + |z.im|) * Real.exp (3 * |z.im|)) :
    ∃ C ≥ 0, ∀ z : ℂ, ‖G z‖ ≤ C * (1 + |z.im|) * Real.exp (3 * |z.im|) := by
  classical
  choose r hr C hC hbound using hlocal
  have hcover : Set.Icc 0 T ⊆ ⋃ t : ℝ, Metric.ball t (r t) := fun x _ =>
    Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hr x)⟩
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover (fun t => Metric.ball t (r t))
    (fun _ => Metric.isOpen_ball) hcover
  refine ⟨∑ t ∈ s, C t, Finset.sum_nonneg (fun t _ => hC t), fun z => ?_⟩
  let k := ⌊z.re / T⌋
  let w := z - ((k : ℝ) * T : ℝ)
  have hwre : w.re = z.re - (k : ℝ) * T := by simp [w]
  have hwim : w.im = z.im := by simp [w]
  have hwG : G w = G z := by simpa [w] using hp.sub_int_mul_eq (x := z) k
  have hw : w.re ∈ Set.Icc 0 T := by
    rw [hwre]
    exact ⟨Int.sub_floor_div_mul_nonneg _ hT, (Int.sub_floor_div_mul_lt _ hT).le⟩
  obtain ⟨t, ht, hwt⟩ := Set.mem_iUnion₂.mp (hs hw)
  have hc : C t ≤ ∑ a ∈ s, C a := Finset.single_le_sum (fun a _ => hC a) ht
  calc
    ‖G z‖ = ‖G w‖ := congrArg norm hwG.symm
    _ ≤ C t * (1 + |w.im|) * Real.exp (3 * |w.im|) :=
      hbound t w (by simpa only [Metric.mem_ball, Real.dist_eq] using hwt)
    _ ≤ _ := by rw [hwim]; gcongr

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
