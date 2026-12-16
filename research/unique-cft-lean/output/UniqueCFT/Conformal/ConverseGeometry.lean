module

public import UniqueCFT.Conformal.InversionGeometry
public import UniqueCFT.Field.SimilarityLaw

/-! Conformal covariance determines the action of every special conformal
transformation wherever its denominator is positive. Inverting around the
pole of the map allows individual insertions at the origin. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTInfra.Foundation QFTModel.Ising3D.QuantumFieldTheory

/-- Interchange dilation of the parameter and dilation of the insertion. -/
theorem specialDenom_dilate (r : ℝ) (e x : Point 2) :
    specialDenom (r • e) x = specialDenom e (r • x) := by
  simp only [specialDenom, sqLength_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

theorem specialMap_dilate {r : ℝ} (hr : r ≠ 0) (e x : Point 2) :
    specialMap (r • e) x = r⁻¹ • specialMap e (r • x) := by
  rw [specialMap, specialMap, specialDenom_dilate, sqLength_smul]
  funext j
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  field_simp

/-- For a nonzero parameter, the denominator is a squared distance
after dilation and translation by the normalized parameter. -/
theorem specialDenom_eq_sqLength (r : ℝ) {e : Point 2} (he : sqLength e = 1) (x : Point 2) :
    specialDenom (r • e) x = sqLength (r • x - e) := by
  rw [specialDenom_dilate, ← specialDenom_translate_one he, sub_add_cancel]

/-- A positive denominator and unit normal permit decomposition as
a similarity, unit inversion, and another similarity. -/
theorem specialMap_eq_similarity_inv {r : ℝ} (hr : r ≠ 0) {e x : Point 2}
    (he : sqLength e = 1) (hx : r • x - e ≠ 0) :
    specialMap (r • e) x =
      r⁻¹ • (axisReflection e).mulVec ((radius (r • x - e) ^ 2)⁻¹ • (r • x - e)) +
        r⁻¹ • (-e) := by
  have h := specialMap_translate he hx
  rw [sub_add_cancel] at h
  rw [specialMap_dilate hr, h, smul_add]

variable {Δ : ℝ} {K : CorrelationKernel}

/-- Inversion covariance at one order of the magnetic field. -/
def InversionAt (d : ℝ) (L : CorrelationKernel) (n : ℕ) : Prop :=
  ∀ x : Config 2 n, Function.Injective x → (∀ i, x i ≠ 0) →
    L n (fun i => (radius (x i) ^ 2)⁻¹ • x i) =
      (∏ i, radius (x i) ^ (2 * d)) * L n x

private theorem special_covariant_dilate_unit {n : ℕ}
    (hsim : SimilarityCovariant Δ K) (hinv : InversionAt Δ K n)
    {r : ℝ} (hr : 0 < r) {e : Point 2} (he : sqLength e = 1)
    {x : Config 2 n} (hx : Function.Injective x)
    (hp : ∀ i, 0 < specialDenom (r • e) (x i)) :
    K n (fun i => specialMap (r • e) (x i)) =
      (∏ i, specialDenom (r • e) (x i) ^ Δ) * K n x := by
  let y := fun i => r • x i - e
  let z := fun i => (radius (y i) ^ 2)⁻¹ • y i
  have h0 (i) : y i ≠ 0 := by
    have hpos : 0 < sqLength (y i) := by
      simpa only [specialDenom_eq_sqLength r he, y] using hp i
    intro hy
    simp [hy, sqLength] at hpos
  have hy : Function.Injective y := by
    intro i j hij
    exact hx (smul_right_injective (Point 2) hr.ne' (sub_left_inj.mp hij))
  have hm (i) : specialMap (r • e) (x i) =
      r⁻¹ • (axisReflection e).mulVec (z i) + r⁻¹ • (-e) :=
    specialMap_eq_similarity_inv hr.ne' he (h0 i)
  have hz : Function.Injective z := by
    intro i j hij
    apply hx
    apply specialMap_injective (hp i) (hp j)
    rw [hm i, hm j, hij]
  have ht : K n y = r ^ (-(n : ℝ) * Δ) * K n x := by
    simpa only [y, sub_eq_add_neg, Matrix.one_mulVec] using
      hsim n x hx 1 (-e) r (by simp) hr
  have hw (i) : radius (y i) ^ (2 * Δ) = specialDenom (r • e) (x i) ^ Δ := by
    rw [specialDenom_eq_sqLength r he, ← radius_sq]
    simpa only [Nat.cast_ofNat, y] using
      Real.rpow_natCast_mul (show 0 ≤ radius (y i) from Real.sqrt_nonneg _) 2 Δ
  have hi : K n z = (∏ i, specialDenom (r • e) (x i) ^ Δ) * K n y := by
    simpa only [z, hw] using hinv y hy h0
  have hf := hsim n z hz (axisReflection e) (r⁻¹ • (-e)) r⁻¹
    (axisReflection_orthogonal he) (inv_pos.mpr hr)
  simp only [hm, hf, hi, ht, Real.inv_rpow hr.le]
  have hpow := (Real.rpow_pos_of_pos hr (-(n : ℝ) * Δ)).ne'
  field_simp

/-- Finite covariance for special conformal transformations. Positivity
at the endpoint suffices, regardless of the positions of intermediate poles. -/
theorem special_covariant_at_of_inversion {n : ℕ}
    (hsim : SimilarityCovariant Δ K) (hinv : InversionAt Δ K n)
    {x : Config 2 n} (hx : Function.Injective x) {b : Point 2}
    (hp : ∀ i, 0 < specialDenom b (x i)) :
    K n (fun i => specialMap b (x i)) =
      (∏ i, specialDenom b (x i) ^ Δ) * K n x := by
  by_cases hb : b = 0
  · simp [hb, specialMap, specialDenom, sqLength]
  let r := radius b
  let e := r⁻¹ • b
  have hr : 0 < r := by
    apply Real.sqrt_pos.mpr
    simpa only [sqLength, dotProduct, sq] using sqLength_pos hb
  have he : sqLength e = 1 := by
    rw [show e = r⁻¹ • b from rfl, sqLength_smul, ← radius_sq]
    change r⁻¹ ^ 2 * r ^ 2 = 1
    field_simp
  have hparam : r • e = b := smul_inv_smul₀ hr.ne' b
  rw [← hparam] at hp ⊢
  exact special_covariant_dilate_unit hsim hinv hr he hx hp

/-- Conformal covariance controls all admissible endpoints. -/
theorem special_covariant_at_of_conformal (h : IsConformallyCovariant Δ K)
    {n : ℕ} {x : Config 2 n} (hx : Function.Injective x) {b : Point 2}
    (hp : ∀ i, 0 < specialDenom b (x i)) :
    K n (fun i => specialMap b (x i)) =
      (∏ i, specialDenom b (x i) ^ Δ) * K n x :=
  special_covariant_at_of_inversion (fun m y hy => (h m y hy).1)
    (fun y hy => (h n y hy).2) hx hp

/-- In particular every pole-free straight segment is admissible. -/
theorem special_covariant_of_conformal (h : IsConformallyCovariant Δ K) :
    SpecialCovariant Δ K := by
  intro n x hx b hp
  exact special_covariant_at_of_conformal h hx (fun i =>
    by simpa only [one_smul] using hp 1 ⟨zero_le_one, le_rfl⟩ i)

end UniqueCFT
end
