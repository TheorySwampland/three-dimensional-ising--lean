module

public import NonzeroQFT.SelectionMMS

/-! Uniform site counts and physical separation for translates of compact supports. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom
open scoped BigOperators

/-- A compactly supported function vanishes outside a ball with positive integer radius. -/
theorem exists_support_radius {E : Type*} [Zero E] {f : Point 2 → E}
    (hf : HasCompactSupport f) : ∃ K : ℕ, 0 < K ∧ ∀ z, f z ≠ 0 → ‖z‖ ≤ K := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Point 2)).mp hf.isBounded
  obtain ⟨k, hk⟩ := exists_nat_ge r
  refine ⟨k + 1, Nat.succ_pos _, fun z hz => ?_⟩
  have h : ‖z‖ ≤ r := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hr (subset_closure hz)
  exact h.trans (hk.trans (by exact_mod_cast Nat.le_succ k))

/-- The number of lattice sites met by a compact support is uniformly cubic in the
inverse mesh size, independently of the real translation vector. -/
theorem exists_translated_lattice_support {E : Type*} [Zero E] {f : Point 2 → E}
    (hf : HasCompactSupport f) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → ∀ v : Point 2, ∃ A : Finset Site,
      (A.card : ℝ) ≤ C * (N : ℝ)^3 ∧
        ∀ x ∉ A, f (latticePoint (N : ℝ)⁻¹ x - v) = 0 := by
  obtain ⟨k, _, hbound⟩ := exists_support_radius hf
  refine ⟨(2*(k : ℝ)+1)^3, by positivity, ?_⟩
  intro N hN v
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hone : (1 : ℝ) ≤ N := by exact_mod_cast hN
  let I (i : Fin 3) : Finset ℤ :=
    Finset.Icc ⌈(N : ℝ)*(v i - k)⌉ ⌊(N : ℝ)*(v i + k)⌋
  refine ⟨Fintype.piFinset I, ?_, ?_⟩
  · have hcard (i : Fin 3) : (I i).card ≤ (2*k+1)*N := by
      simp only [I, Int.card_Icc]
      have hhi := Int.floor_le ((N : ℝ)*(v i + k))
      have hlo := Int.le_ceil ((N : ℝ)*(v i - k))
      apply Int.toNat_le.mpr
      exact_mod_cast (show
        ((⌊(N : ℝ)*(v i + k)⌋ : ℤ) : ℝ) + 1 - ((⌈(N : ℝ)*(v i - k)⌉ : ℤ) : ℝ) ≤
          (2*(k : ℝ)+1)*(N : ℝ) by linarith)
    have hprod : (Fintype.piFinset I).card ≤ ((2*k+1)*N)^3 := by
      rw [Fintype.card_piFinset]
      calc
        _ ≤ ∏ _i : Fin 3, (2*k+1)*N := Finset.prod_le_prod fun i _ => hcard i
        _ = _ := by simp
    have hprod' : ((Fintype.piFinset I).card : ℝ) ≤ ((2*(k : ℝ)+1)*(N : ℝ))^3 := by
      exact_mod_cast hprod
    simpa only [mul_pow] using hprod'
  · intro x hx
    by_contra h
    apply hx
    apply Fintype.mem_piFinset.mpr
    intro i
    have hi := (norm_le_pi_norm _ i).trans (hbound _ h)
    change |(N : ℝ)⁻¹ * (x i : ℝ) - v i| ≤ k at hi
    rw [inv_mul_eq_div] at hi
    obtain ⟨hl, hu⟩ := abs_le.mp hi
    have hl' : v i - k ≤ (x i : ℝ) / N := by linarith
    have hu' : (x i : ℝ) / N ≤ v i + k := by linarith
    apply Finset.mem_Icc.mpr
    exact ⟨Int.ceil_le.mpr (by simpa [mul_comm] using (le_div_iff₀ hn).mp hl'),
      Int.le_floor.mpr (by simpa [mul_comm] using (div_le_iff₀ hn).mp hu')⟩

theorem latticeRadius_div_eq_norm_sub (N : ℕ) (x y : Site) :
    (latticeRadius (y - x) : ℝ) / N =
      ‖latticePoint (N : ℝ)⁻¹ y - latticePoint (N : ℝ)⁻¹ x‖ := by
  have he : latticePoint (N : ℝ)⁻¹ y - latticePoint (N : ℝ)⁻¹ x =
      (N : ℝ)⁻¹ • latticePoint 1 (y - x) := by
    ext i
    simp [latticePoint, mul_sub]
  rw [he, norm_smul, Real.norm_of_nonneg (by positivity), ← latticeRadius_cast, inv_mul_eq_div]

/-- A sufficiently long translation forces every contributing displacement to exceed
one inverse mesh size, and its physical length to exceed half the translation length. -/
theorem exists_translated_lattice_separation {E F : Type*} [Zero E] [Zero F]
    {f : Point 2 → E} {g : Point 2 → F} (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    ∃ L : ℝ, 0 < L ∧ ∀ N : ℕ, 0 < N → ∀ v : Point 2, L ≤ ‖v‖ → ∀ x y : Site,
      f (latticePoint (N : ℝ)⁻¹ x) ≠ 0 → g (latticePoint (N : ℝ)⁻¹ y - v) ≠ 0 →
        N ≤ latticeRadius (y - x) ∧ ‖v‖ / 2 ≤ (latticeRadius (y - x) : ℝ) / N := by
  obtain ⟨k, hk, hf'⟩ := exists_support_radius hf
  obtain ⟨l, hl, hg'⟩ := exists_support_radius hg
  refine ⟨2 * ((k : ℝ) + l + 1), by positivity, ?_⟩
  intro N hN v hv x y hx hy
  let X := latticePoint (N : ℝ)⁻¹ x
  let Y := latticePoint (N : ℝ)⁻¹ y
  have hY : ‖v - Y‖ ≤ (l : ℝ) := by rw [norm_sub_rev]; exact hg' _ hy
  have hX : ‖X‖ ≤ (k : ℝ) := hf' _ hx
  have hdist : ‖v‖ ≤ l + ‖Y - X‖ + k := by
    calc
      ‖v‖ = ‖(v - Y) + (Y - X) + X‖ := by congr 1; abel
      _ ≤ ‖(v - Y) + (Y - X)‖ + ‖X‖ := norm_add_le _ _
      _ ≤ _ := by linarith [norm_add_le (v - Y) (Y - X)]
  have hsep : ‖v‖ / 2 ≤ (latticeRadius (y - x) : ℝ) / N := by
    rw [latticeRadius_div_eq_norm_sub]
    change ‖v‖ / 2 ≤ ‖Y - X‖
    linarith
  refine ⟨?_, hsep⟩
  have hone : (1 : ℝ) ≤ ‖v‖ / 2 := by linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) l]
  exact_mod_cast (show (N : ℝ) ≤ (latticeRadius (y - x) : ℝ) by
    simpa using (le_div_iff₀ (Nat.cast_pos.mpr hN : 0 < (N : ℝ))).mp (hone.trans hsep))

end ConstructiveQFT.Model.Ising3D.ScalingLimit
