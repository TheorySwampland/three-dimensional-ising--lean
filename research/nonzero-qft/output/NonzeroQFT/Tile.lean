module

public import NonzeroQFT.SelectionInput
public import NonzeroQFT.TileDecay

/-! A partition of the lattice into translates of one block on the normalization probe's plateau. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

def tileSide (N : ℕ) : ℤ := ↑(N / 8) + 1

private theorem side_pos (N : ℕ) : 0 < tileSide N := by unfold tileSide; omega

/-- The unshifted block at reciprocal mesh 1/N. -/
def tileShape (N : ℕ) : Finset Site :=
  Fintype.piFinset fun _ => Finset.Ico 0 (tileSide N)

/-- Euclidean quotients label the translated blocks, also for negative sites. -/
def tileIndex (N : ℕ) (x : Site) : Site := fun i => x i / tileSide N

def tileOrigin (N : ℕ) (k : Site) : Site := fun i => tileSide N * k i

def tileRemainder (N : ℕ) (x : Site) : Site := fun i => x i % tileSide N

theorem tileOrigin_add_remainder (N : ℕ) (x : Site) :
    tileOrigin N (tileIndex N x) + tileRemainder N x = x := by
  funext i
  exact Int.mul_ediv_add_emod _ _

theorem tileRemainder_mem (N : ℕ) (x : Site) : tileRemainder N x ∈ tileShape N := by
  apply Fintype.mem_piFinset.mpr
  intro i
  exact Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ (side_pos N).ne', Int.emod_lt_of_pos _ (side_pos N)⟩

private theorem mem_tileShape {N : ℕ} {y : Site} (hy : y ∈ tileShape N) (i : Fin 3) :
    0 ≤ y i ∧ y i < tileSide N := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hy i)

/-- Each site is uniquely a translate of a site of the unshifted finite block. -/
def tileEquiv (N : ℕ) : (Site × ↥(tileShape N)) ≃ Site where
  toFun u := tileOrigin N u.1 + u.2.val
  invFun x := (tileIndex N x, ⟨tileRemainder N x, tileRemainder_mem N x⟩)
  right_inv := tileOrigin_add_remainder N
  left_inv := by
    rintro ⟨k,y⟩
    apply Prod.ext
    · funext i
      have h := mem_tileShape y.property i
      change (tileSide N * k i + y.val i) / tileSide N = k i
      rw [Int.mul_add_ediv_left _ _ (side_pos N).ne', Int.ediv_eq_zero_of_lt h.1 h.2, add_zero]
    · apply Subtype.ext
      funext i
      have h := mem_tileShape y.property i
      change (tileSide N * k i + y.val i) % tileSide N = y.val i
      rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt h.1 h.2]

theorem tileEquiv_apply (N : ℕ) (k : Site) (y : ↥(tileShape N)) :
    tileEquiv N (k,y) = tileOrigin N k + y.val := rfl

theorem tileIndex_tileEquiv (N : ℕ) (k : Site) (y : ↥(tileShape N)) :
    tileIndex N (tileEquiv N (k,y)) = k :=
  congrArg Prod.fst ((tileEquiv N).symm_apply_apply (k,y))

theorem selectionProbe_tileShape {N : ℕ} (hN : 0 < N) (y : ↥(tileShape N)) :
    selectionProbe.test (latticePoint (N : ℝ)⁻¹ y.val) = 1 := by
  apply selectionProbeBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/4)).mpr
  intro i
  have hy := mem_tileShape y.property i
  have hbound : (8 : ℤ) * y.val i ≤ N := by unfold tileSide at hy; omega
  change ‖(N : ℝ)⁻¹ * (y.val i : ℝ)‖ ≤ 1/4
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hn.le) (by exact_mod_cast hy.1)),
    inv_mul_eq_div, div_le_iff₀ hn]
  linarith [show (8 : ℝ) * y.val i ≤ N by exact_mod_cast hbound]

theorem selectionProbe_tileRemainder {N : ℕ} (hN : 0 < N) (x : Site) :
    selectionProbe.test (latticePoint (N : ℝ)⁻¹ (tileRemainder N x)) = 1 :=
  selectionProbe_tileShape hN ⟨_, tileRemainder_mem N x⟩

theorem tileIndex_norm_le (N : ℕ) (hN : 0 < N) (x : Site) :
    ‖latticePoint 1 (tileIndex N x)‖ ≤ 8 * ‖latticePoint (N : ℝ)⁻¹ x‖ + 1 := by
  have hL : 0 < (tileSide N : ℝ) := by exact_mod_cast side_pos N
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hw : (N : ℝ) ≤ 8 * (tileSide N : ℝ) := by
    exact_mod_cast (show (N : ℤ) ≤ 8 * tileSide N by unfold tileSide; omega)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  simp only [latticePoint, one_mul, Real.norm_eq_abs]
  apply (mul_le_mul_iff_right₀ hL).mp
  let r := tileRemainder N x i
  have hr := mem_tileShape (tileRemainder_mem N x) i
  have he : (tileSide N : ℝ) * (tileIndex N x i : ℝ) = (x i : ℝ) - (r : ℝ) := by
    have hz := congrFun (tileOrigin_add_remainder N x) i
    change tileSide N * tileIndex N x i + r = x i at hz
    exact_mod_cast (eq_sub_of_add_eq hz)
  have hcoord : |(x i : ℝ)| ≤ (N : ℝ) * ‖latticePoint (N : ℝ)⁻¹ x‖ := by
    have h := norm_le_pi_norm (latticePoint (N : ℝ)⁻¹ x) i
    change ‖(N : ℝ)⁻¹ * (x i : ℝ)‖ ≤ _ at h
    rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), Real.norm_eq_abs, inv_mul_eq_div] at h
    simpa [mul_comm] using (div_le_iff₀ hn).mp h
  calc
    (tileSide N : ℝ) * |(tileIndex N x i : ℝ)| =
        |(x i : ℝ) - (r : ℝ)| := by rw [← he, abs_mul, abs_of_pos hL]
    _ ≤ |(x i : ℝ)| + |(r : ℝ)| := abs_sub _ _
    _ ≤ (N : ℝ) * ‖latticePoint (N : ℝ)⁻¹ x‖ + tileSide N := by
      rw [abs_of_nonneg (show 0 ≤ (r : ℝ) by exact_mod_cast hr.1)]
      exact add_le_add hcoord (by exact_mod_cast hr.2.le)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hw (norm_nonneg (latticePoint (N : ℝ)⁻¹ x))]

/-- The block envelopes work for all reciprocal integer meshes with the same summable weights. -/
theorem exists_tile_bound :
    ∃ (w : Site → ℝ) (q : Seminorm ℝ RealTest), Summable w ∧ Continuous q ∧
      (∀ b, 0 ≤ w b) ∧ ∀ (N : ℕ), 0 < N → ∀ x (f : RealTest),
      ‖f (latticePoint (N : ℝ)⁻¹ x)‖ ≤ w (tileIndex N x) * q f :=
  exists_tile_bound_of_norm_le tileIndex_norm_le

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
