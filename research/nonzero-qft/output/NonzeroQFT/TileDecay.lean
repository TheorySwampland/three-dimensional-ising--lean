module

public import NonzeroQFT.MagnetizationDecay

/-! A summable envelope for Schwartz samples indexed by lattice tiles. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom

/-- The shifted inverse fourth powers of the norms of the unit lattice points are summable. -/
theorem summable_one_add_latticePoint_norm_pow_inv :
    Summable (fun b : Site => (1 + ‖latticePoint 1 b‖)⁻¹ ^ 4) := by
  classical
  let v := Function.update (fun b : Site => ‖latticePoint 1 b‖⁻¹ ^ 4) 0 1
  have hv : Summable v := (summable_latticePoint_inv_pow (a := 1) one_pos).update 0 1
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ hv
  intro b
  by_cases hb : b = 0
  · subst b
    have hzero : latticePoint 1 (0 : Site) = 0 := by
      funext i
      simp [latticePoint]
    simp [v, hzero]
  · have hpos : 0 < ‖latticePoint 1 b‖ := by
      apply norm_pos_iff.mpr
      intro hz
      apply hb
      funext i
      have hi := congrFun hz i
      simpa [latticePoint] using hi
    simp only [v, Function.update_of_ne hb]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hpos (by linarith)) 4

/-- Tile indices whose norm is controlled by the physical position give a common
summable envelope for Schwartz samples on every positive reciprocal mesh. -/
theorem exists_tile_bound_of_norm_le {idx : ℕ → Site → Site}
    (hidx : ∀ (N : ℕ), 0 < N → ∀ x,
      ‖latticePoint 1 (idx N x)‖ ≤ 8 * ‖latticePoint (N : ℝ)⁻¹ x‖ + 1) :
    ∃ (w : Site → ℝ) (q : Seminorm ℝ RealTest),
      Summable w ∧ Continuous q ∧ (∀ b, 0 ≤ w b) ∧
      ∀ (N : ℕ), 0 < N → ∀ x (f : RealTest),
        ‖f (latticePoint (N : ℝ)⁻¹ x)‖ ≤ w (idx N x) * q f := by
  classical
  let C : ℝ := 8 ^ 4 * 2 ^ 4
  let w : Site → ℝ := fun b => C / (1 + ‖latticePoint 1 b‖) ^ 4
  let q : Seminorm ℝ RealTest :=
    (Finset.Iic (4, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2)
  have hw_nonneg (b : Site) : 0 ≤ w b := by
    dsimp [w, C]
    positivity
  refine ⟨w, q, ?_, ?_, hw_nonneg, ?_⟩
  · simpa only [w, div_eq_mul_inv, inv_pow] using
      summable_one_add_latticePoint_norm_pow_inv.mul_left C
  · exact (schwartz_withSeminorms ℝ (Point 2) ℝ).continuous_finsetSup_seminorm _
  · intro N hN x f
    let y := latticePoint (N : ℝ)⁻¹ x
    have hnorm : 1 + ‖latticePoint 1 (idx N x)‖ ≤ 8 * (1 + ‖y‖) := by
      have hb := hidx N hN x
      change ‖latticePoint 1 (idx N x)‖ ≤ 8 * ‖y‖ + 1 at hb
      linarith
    have hSchwartz : (1 + ‖y‖) ^ 4 * ‖f y‖ ≤ 2 ^ 4 * q f := by
      simpa [q] using
        SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (4, 0))
          (k := 4) (n := 0) le_rfl le_rfl f y
    change ‖f y‖ ≤ C / (1 + ‖latticePoint 1 (idx N x)‖) ^ 4 * q f
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc
      _ ≤ ‖f y‖ * (8 * (1 + ‖y‖)) ^ 4 := by
        gcongr
      _ = 8 ^ 4 * ((1 + ‖y‖) ^ 4 * ‖f y‖) := by rw [mul_pow]; ring
      _ ≤ 8 ^ 4 * (2 ^ 4 * q f) := mul_le_mul_of_nonneg_left hSchwartz (by positivity)
      _ = C * q f := by
        dsimp only [C]
        rw [mul_assoc]

end ConstructiveQFT.Model.Ising3D.ScalingLimit
