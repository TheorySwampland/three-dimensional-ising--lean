module

public import UniqueCFT.Conformal.InversionGeometry
public import UniqueCFT.Field.SimilarityLaw

/-! From special conformal covariance on pole-free segments to inversion
covariance at all finite nonzero configurations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTInfra.Foundation QFTModel.Ising3D.QuantumFieldTheory

variable {Δ : ℝ} {K : CorrelationKernel}

/-- The local scale factor of the translated special map is that of inversion. -/
theorem specialDenom_translate_rpow {b : Point 2} (hb : sqLength b = 1) (x : Point 2) (d : ℝ) :
    specialDenom b (x + b) ^ d = radius x ^ (2 * d) := by
  rw [specialDenom_translate_one hb, ← radius_sq]
  have hr : 0 ≤ radius x := Real.sqrt_nonneg _
  simpa using (Real.rpow_natCast_mul hr 2 d).symm

/-- Combine translations and a reflection with a single special conformal
flow. Its axis can be chosen separately for each finite configuration. -/
theorem inversion_of_special (hs : SimilarityCovariant Δ K) (hk : SpecialCovariant Δ K)
    {n : ℕ} (x : Config 2 n) (hx : Function.Injective x) (h0 : ∀ i, x i ≠ 0) :
    K n (fun i => (radius (x i) ^ 2)⁻¹ • x i) =
      (∏ i, radius (x i) ^ (2 * Δ)) * K n x := by
  obtain ⟨b, hb, htrans⟩ := exists_transverse_unit x h0
  let y := fun i => (radius (x i) ^ 2)⁻¹ • x i
  have hi : Function.Injective (fun i => x i + b) :=
    fun _ _ h => hx (add_right_cancel h)
  have hp (i) : 0 < specialDenom b (x i + b) := by
    rw [specialDenom_translate_one hb]
    exact sqLength_pos (h0 i)
  have hm (i) : specialMap b (x i + b) = (axisReflection b).mulVec (y i) + -b :=
    specialMap_translate hb (h0 i)
  have hy : Function.Injective y := by
    intro i j he
    apply hi
    apply specialMap_injective (hp i) (hp j)
    rw [hm i, hm j, he]
  have ht := hs n x hx 1 b 1 (by simp) one_pos
  have hr := hs n y hy (axisReflection b) (-b) 1 (axisReflection_orthogonal hb) one_pos
  simp only [Matrix.one_mulVec, one_smul, Real.one_rpow, one_mul] at ht hr
  have hpath := hk n (fun i => x i + b) hi b
    (fun t _ i => specialDenom_translate_pos hb (htrans i) t)
  simp only [hm, specialDenom_translate_rpow hb, ht, hr] at hpath
  exact hpath

/-- Similarities and pole-free special conformal flows give both covariance
clauses for the same kernel and the same dimension. -/
theorem conformal_of_special (hs : SimilarityCovariant Δ K) (hk : SpecialCovariant Δ K) :
    IsConformallyCovariant Δ K :=
  fun n x hx => ⟨hs n x hx, inversion_of_special hs hk x hx⟩

end UniqueCFT
end
