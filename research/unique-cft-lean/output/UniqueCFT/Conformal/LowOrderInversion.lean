module

public import UniqueCFT.Conformal.ConverseGeometry
public import UniqueCFT.Field.TwoPointGeometry

/-! Scalar inversion at orders zero and two is a consequence of similarity
covariance. The Euclidean chord formula also gives injectivity away from
the pole in every order. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTInfra.Foundation QFTModel.Ising3D.QuantumFieldTheory

/-- The distance between two inverted points is the old distance divided
by the product of their distances to the pole. -/
theorem radius_sub_inversion {x y : Point 2} (hx : x ≠ 0) (hy : y ≠ 0) :
    radius ((radius x ^ 2)⁻¹ • x - (radius y ^ 2)⁻¹ • y) =
      radius (x - y) / (radius x * radius y) := by
  have hx' := radius_pos_of_ne x hx
  have hy' := radius_pos_of_ne y hy
  have hn (z : Point 2) : 0 ≤ radius z := Real.sqrt_nonneg _
  apply (sq_eq_sq₀ (hn _)
    (div_nonneg (hn _) (mul_nonneg hx'.le hy'.le))).mp
  rw [radius_sq, div_pow, radius_sq (x - y), mul_pow]
  simp only [sqLength, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, ← radius_sq_eq_dotProduct x, ← radius_sq_eq_dotProduct y]
  field_simp
  ring

/-- Inversion is injective on any finite configuration omitting the pole. -/
theorem injective_inverted_config {n : ℕ} {x : Config 2 n} (hx : Function.Injective x)
    (h0 : ∀ i, x i ≠ 0) :
    Function.Injective (fun i => (radius (x i) ^ 2)⁻¹ • x i) := by
  intro i j he
  dsimp only at he
  by_contra hne
  have hp : 0 < radius (x i - x j) / (radius (x i) * radius (x j)) :=
    div_pos (radius_pos_of_ne _ (sub_ne_zero.mpr (hx.ne hne)))
      (mul_pos (radius_pos_of_ne _ (h0 i)) (radius_pos_of_ne _ (h0 j)))
  rw [← radius_sub_inversion (h0 i) (h0 j), he, sub_self] at hp
  simp [radius] at hp

variable {K : CorrelationKernel} {Δ : ℝ}

/-- No point or weight moves in the empty configuration. -/
theorem inversion_zero : InversionAt Δ K 0 := by
  intro x _ _
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  exact congrArg (K 0) (Subsingleton.elim _ _)

/-- The scalar primary law for a pair is already fixed by similarity. -/
theorem SimilarityCovariant.inversion_two (h : SimilarityCovariant Δ K) :
    InversionAt Δ K 2 := by
  intro x hx h0
  let y := fun i => (radius (x i) ^ 2)⁻¹ • x i
  have hy : Function.Injective y := injective_inverted_config hx h0
  let e : Point 2 := ![1, 0, 0]
  have he : radius e = 1 := by norm_num [radius, e, Fin.sum_univ_succ]
  have formula (z : Config 2 2) (hz : Function.Injective z) :
      K 2 z = radius (z 0 - z 1) ^ (-2 * Δ) * K 2 ![e, 0] := by
    have hpair : ![z 0, z 1] = z := by funext i; fin_cases i <;> rfl
    simpa only [hpair] using h.two_point_formula he _ _ (hz.ne (show (0 : Fin 2) ≠ 1 by decide))
  rw [formula y hy, formula x hx, Fin.prod_univ_two]
  have h₀ := (radius_pos_of_ne _ (h0 0)).le
  have h₁ := (radius_pos_of_ne _ (h0 1)).le
  have hxy : 0 ≤ radius (x 0 - x 1) := Real.sqrt_nonneg _
  dsimp only [y]
  rw [radius_sub_inversion (h0 0) (h0 1), Real.div_rpow hxy (mul_nonneg h₀ h₁),
    neg_mul, Real.rpow_neg (mul_nonneg h₀ h₁), div_inv_eq_mul, Real.mul_rpow h₀ h₁]
  ring

end UniqueCFT
end
