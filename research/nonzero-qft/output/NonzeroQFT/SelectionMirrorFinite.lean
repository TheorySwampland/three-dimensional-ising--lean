module

public import NonzeroQFT.MirrorBox
import NonzeroQFT.SelectionAssociationFinite
import NonzeroQFT.SelectionAssociationWeight

/-! Native reflection comparison of two-point functions in finite free boxes. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open scoped BigOperators

private theorem sum_product_half_weight {P : Type*} [Fintype P]
    (A B W : P → ℝ) (d : ℝ) :
    (∑ p, ∑ n, A p * B n * (W p * W n / d)) =
      ((∑ p, A p * W p) * ∑ n, B n * W n) / d := by
  rw [Finset.sum_mul, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro n _
  ring

private theorem sum_mirror_layer_le {P : Type*} [Fintype P]
    (A B W : P → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (h : (∑ p, A p * W p) * (∑ p, B p * W p) ≤
      (∑ p, W p) * ∑ p, (A p * B p) * W p) :
    (∑ p, ∑ n, A p * B n * (W p * W n / d)) ≤
      ∑ p, ∑ n, A p * B p * (W p * W n / d) := by
  rw [sum_product_half_weight]
  calc
    _ ≤ ((∑ p, (A p * B p) * W p) * ∑ n, W n) / d :=
      div_le_div_of_nonneg_right (by simpa only [mul_comm] using h) hd
    _ = ∑ p, ∑ n, (A p * B p) * (fun _ : P => (1 : ℝ)) n * (W p * W n / d) := by
      rw [sum_product_half_weight]
      simp only [one_mul]
    _ = _ := by simp only [mul_one]

private theorem monotone_localSpin_free {r : ℕ} (x : Site) :
    Monotone (fun σ : BoxConfig r => localSpin .free σ x) := by
  intro σ τ hστ
  by_cases hx : x ∈ box r
  · simp only [localSpin, dite_eq_left hx]
    have h : σ ⟨x, hx⟩ ≤ τ ⟨x, hx⟩ := hστ ⟨x, hx⟩
    generalize hσ : σ ⟨x, hx⟩ = u at h ⊢
    generalize hτ : τ ⟨x, hx⟩ = v at h ⊢
    cases u <;> cases v <;> norm_num at h ⊢
    exact (by decide : ¬ (true ≤ false)) h
  · simp [localSpin, hx]

/-- In a free box, reflecting the second site cannot increase its correlation with
a first site on the same closed half of a native mirror. -/
theorem LatticeMirror.boxExpectation_localSpin_mul_reflect_le (m : LatticeMirror)
    {r : ℕ} {β : ℝ} (hβ : 0 ≤ β) (x y : Site)
    (hx : 0 ≤ m.height x) (hy : 0 ≤ m.height y) :
    boxExpectation r β .free (fun σ => localSpin .free σ x * localSpin .free σ (m.site y)) ≤
      boxExpectation r β .free (fun σ => localSpin .free σ x * localSpin .free σ y) := by
  classical
  let b : m.PositiveConfig r := ⊥
  let A (z : m.ZeroConfig r) (p : m.PositiveConfig r) : ℝ :=
    localSpin .free (m.glue z p b) x
  let B (z : m.ZeroConfig r) (p : m.PositiveConfig r) : ℝ :=
    localSpin .free (m.glue z p b) y
  let W (z : m.ZeroConfig r) (p : m.PositiveConfig r) : ℝ :=
    weight β .free (m.glue z p b)
  have hglue (z : m.ZeroConfig r) : Monotone (fun p : m.PositiveConfig r => m.glue z p b) := by
    intro p q hpq
    apply inf_eq_left.mp
    rw [m.glue_inf z p q b, inf_eq_left.mpr hpq]
  have hX (z : m.ZeroConfig r) (p n : m.PositiveConfig r) :
      localSpin .free (m.glue z p n) x = A z p :=
    m.localSpin_glue_eq_of_nonneg z p n b x hx
  have hY (z : m.ZeroConfig r) (p n : m.PositiveConfig r) :
      localSpin .free (m.glue z p n) y = B z p :=
    m.localSpin_glue_eq_of_nonneg z p n b y hy
  have hYr (z : m.ZeroConfig r) (p n : m.PositiveConfig r) :
      localSpin .free (m.glue z p n) (m.site y) = B z n := by
    rw [← m.localSpin_reflect, m.glue_reflect, hY]
  have hW (z : m.ZeroConfig r) (p : m.PositiveConfig r) : 0 ≤ W z p :=
    (Real.exp_pos _).le
  have hlog (z : m.ZeroConfig r) (p q : m.PositiveConfig r) :
      W z p * W z q ≤ W z (p ⊓ q) * W z (p ⊔ q) := by
    dsimp only [W]
    rw [← m.glue_inf z p q b, ← m.glue_sup z p q b]
    exact free_weight_logSupermodular hβ _ _
  unfold boxExpectation
  apply div_le_div_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  rw [m.sum_boxConfig_eq_sum_glue, m.sum_boxConfig_eq_sum_glue]
  apply Finset.sum_le_sum
  intro z _
  calc
    _ = ∑ p, ∑ n, A z p * B z n * (W z p * W z n / W z b) := by
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro n _
      simp only [hX z p n, hYr z p n, m.weight_factor β z p n b, W]
    _ ≤ ∑ p, ∑ n, A z p * B z p * (W z p * W z n / W z b) :=
      sum_mirror_layer_le (A z) (B z) (W z) (hW z b)
        (sum_mul_le_of_logSupermodular (hW z) (hlog z)
          ((monotone_localSpin_free x).comp (hglue z))
          ((monotone_localSpin_free y).comp (hglue z)))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro n _
      simp only [hX z p n, hY z p n, m.weight_factor β z p n b, W]

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
