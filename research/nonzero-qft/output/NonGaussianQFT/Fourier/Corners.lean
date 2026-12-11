module

public import NonGaussianQFT.Fourier.Basic
import NonzeroQFT.AtlasUpperCubeGeometry

/-! The product of three coordinate differences of a cube indicator.
The physical form is a sum over pairs of corners, while the Fourier
multiplier is a product of three independent one-dimensional factors. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice.Fourier

/-- A finite cube indicator, with the radius in lattice units. -/
def cube (m : ℕ) : Profile where
  support := box m
  toFun x := if x ∈ box m then 1 else 0
  mem_support_toFun x := by simp

/-- The eight signed translates of a profile at spacing `L`. -/
def corners (L : ℕ) (u : Profile) : Profile :=
  ∑ ε : Fin 3 → Bool, cornerSign ε • shift (offset L ε) u

private theorem cube_mem {x : Site} {m : ℕ} (hx : x ∈ box m) : cube m x = 1 :=
  ite_eq_left hx

theorem dot_cube (m : ℕ) : dot (cube m) (cube m) = ((box m).card : ℝ) := by
  rw [dot_eq]
  change (∑ x ∈ box m, cube m x * cube m x) = _
  exact (Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) fun x hx => by simp [cube_mem hx]).trans
    (by simp)

theorem dot_cube_le {k : ℕ} (hk : 0 < k) : dot (cube (2*k)) (cube (2*k)) ≤ 125 * (k : ℝ)^3 := by
  rw [dot_cube, box_card_cast, show (125 : ℝ) = 5^3 by norm_num, ← mul_pow]
  push_cast
  gcongr
  have : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  linarith

private def kernel (G : Site → ℝ) : LinearMap.BilinForm ℝ Profile :=
  Finsupp.linearCombination ℝ fun x => applySum (fun y => G (y - x))

private theorem form_eq_kernel (G : Site → ℝ) (u v : Profile) : form G u v = kernel G u v := by
  simp only [form, kernel, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, applySum_eq, Finset.mul_sum, mul_assoc]

private theorem kernel_cube (G : Site → ℝ) (m : ℕ) (z w : Site) :
    kernel G (shift z (cube m)) (shift w (cube m)) =
      ∑ x ∈ box m, ∑ y ∈ box m, G (y - x + (w - z)) := by
  rw [← form_eq_kernel]
  simp only [form, support_shift, Finset.sum_map, Equiv.toEmbedding_apply,
    Equiv.coe_addRight, shift_apply, add_sub_cancel_right]
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
  rw [cube_mem hx, cube_mem hy, one_mul, one_mul]
  congr 1
  abel

/-- The covariance form of the high-pass cube is the signed sum of all
within-cube and between-cube terms. -/
theorem form_corners_cube (G : Site → ℝ) (L m : ℕ) :
    form G (corners L (cube m)) (corners L (cube m)) =
      ∑ ε : Fin 3 → Bool, ∑ δ : Fin 3 → Bool, cornerSign ε * cornerSign δ *
        ∑ x ∈ box m, ∑ y ∈ box m, G (y - x + (offset L δ - offset L ε)) := by
  rw [form_eq_kernel, corners, map_sum (kernel G), LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [map_smul, LinearMap.smul_apply, map_sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [map_smul, smul_eq_mul, kernel_cube, mul_assoc]

private theorem corner_factor (L : ℕ) (θ : Fin 3 → ℝ) :
    (∑ ε : Fin 3 → Bool, (cornerSign ε : ℂ) * phase θ (offset L ε)) =
      ∏ i, (1 - Complex.exp (↑((L : ℝ) * θ i) * Complex.I)) := by
  let f (i : Fin 3) (b : Bool) : ℂ :=
    (if b then -1 else 1) * Complex.exp (↑(θ i * (if b then (L : ℝ) else 0)) * Complex.I)
  have h (i : Fin 3) : 1 - Complex.exp (↑((L : ℝ) * θ i) * Complex.I) = ∑ b : Bool, f i b := by
    simp [f, mul_comm (L : ℝ), sub_eq_add_neg, add_comm]
  simp_rw [h]
  rw [Fintype.prod_sum (κ := fun _ : Fin 3 => Bool)]
  refine Finset.sum_congr rfl fun ε _ => ?_
  simp only [f, Finset.prod_mul_distrib, cornerSign, Complex.ofReal_prod, phase,
    Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum, offset, Int.cast_ite, Int.cast_natCast,
    Int.cast_zero, apply_ite (Complex.ofReal : ℝ → ℂ), Complex.ofReal_neg, Complex.ofReal_one]

/-- Each of the three differences acts by a single factor of the
one-dimensional dispersion on the squared modulus of the wave. -/
theorem norm_wave_corners_sq (L : ℕ) (u : Profile) (θ : Fin 3 → ℝ) :
    ‖wave (corners L u) θ‖^2 = (∏ i, dispersion ((L : ℝ) * θ i)) * ‖wave u θ‖^2 := by
  have hw : wave (corners L u) θ =
      (∑ ε : Fin 3 → Bool, (cornerSign ε : ℂ) * phase θ (offset L ε)) * wave u θ := by
    rw [wave_eq_linearCombination, corners, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [map_smul, Complex.real_smul, ← wave_eq_linearCombination, wave_shift, mul_assoc]
  rw [hw, corner_factor, norm_mul, norm_prod, mul_pow, ← Finset.prod_pow]
  simp only [norm_one_sub_exp_sq]

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice.Fourier
end
