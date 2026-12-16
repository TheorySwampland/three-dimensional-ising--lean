module

public import UniqueCFT.Lattice.Signed.LiftTest
import Mathlib.Tactic.Ring

/-!
# Uniform physical bounds for signed determinants

Fix positive physical radii and an arbitrary scaling limit with a
separated two-point kernel. The physical estimates hold for every
sufficiently fine member of its sequence, with constants independent
of the sequence, the radii and the dimension of the spin records.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Signed

open Filter Mixing QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (translationSite)
open IsingI.BoxHit (density density_pos)

private theorem root_cost {A D C x y : ℝ} (hA : 0 < A) (hD : 0 < D)
    (hC : A * Real.sqrt D ≤ C) (h : x ≤ D * y) : A * Real.sqrt x ≤ C * Real.sqrt y := by
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) hA.le).trans ?_
  rw [Real.sqrt_mul hD.le, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _)

private theorem minor_cost {B D C x y z w ζ : ℝ} (hB : 0 < B) (hζ : 0 < ζ)
    (hC : B * 2^ζ * D ≤ C) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (hxy : x ≤ 2 * y) (hzw : z ≤ D * w) :
    B * x ^ ζ * z ≤ C * y ^ ζ * w := by
  calc
    _ ≤ B * (2 * y) ^ ζ * (D * w) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxy hζ.le) hB.le)
        hzw hz (by positivity)
    _ = B * 2^ζ * D * y ^ ζ * w := by rw [Real.mul_rpow (by norm_num) hy]; ring
    _ ≤ C * y ^ ζ * w := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hy _)) hw

theorem exists_physical_determinant (ν : CriticalState) (hν : SignedDeterminant ν) :
    ∃ b C ζ : ℝ, 2 ≤ b ∧ 0 < C ∧ 0 < ζ ∧
    ∀ {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw} {K : CorrelationKernel},
      IsSubsequentialScalingLimit ν p a μ → RepresentsSeparatedMoments μ K →
      ∀ (o : Point 2) {r R : ℝ}, 0 < r → b*r < R → ∀ U V : Set (Point 2),
        (∀ x ∈ U, dist x o ≤ r) → (∀ x ∈ V, R ≤ dist x o) →
      ∀ᶠ n in atTop, Physical ν (a n) U V (C * Real.sqrt (radial K R / radial K r))
        (C * (r/R)^ζ * (radial K R / radial K r)) := by
  obtain ⟨b₁, A, hb₁, hA, hpair⟩ := exists_unrestricted_exterior ν
  obtain ⟨b₂, B, ζ, _, hB, hζ, hdet⟩ := hν
  obtain ⟨D, hD, hd⟩ := eventually_density ν
  let b := max b₁ b₂
  have hb : 2 ≤ b := hb₁.trans (le_max_left _ _)
  let C := max (A * Real.sqrt D) (B * 2^ζ * D)
  have hc : A * Real.sqrt D ≤ C := le_max_left _ _
  have he : B * 2^ζ * D ≤ C := le_max_right _ _
  refine ⟨b, C, ζ, by exact_mod_cast hb, (by positivity : 0 < A * Real.sqrt D).trans_le hc, hζ, ?_⟩
  intro p a μ K hμ hK o r R hr hsep U V hU hV
  have hR := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg b) hr.le) hsep
  have hk := div_pos (TwoPoint.radial_pos hμ hK hR) (TwoPoint.radial_pos hμ hK hr)
  filter_upwards [eventually_separated_radii hμ.1 hr hR hsep
    (tendsto_inner hμ.1 hr) (tendsto_outer hμ.1 hR), hd hμ hK hr hR] with n hn hdn
  obtain ⟨hi, ho, hs, hy⟩ := hn
  have hs₁ := (Nat.mul_le_mul_right _ (le_max_left b₁ b₂)).trans hs
  have hs₂ := (Nat.mul_le_mul_right _ (le_max_right b₁ b₂)).trans hs
  have ha := hμ.1.1 n
  constructor
  · intro F H hf hh
    obtain ⟨S, hS, lf⟩ := hf
    obtain ⟨T, hT, lh⟩ := hh
    have ht := hpair (translationSite (a n) o) _ _ hi hs₁ S T
      (support_inner ha hU hS) (support_outer ha hV hT) F H lf lh 0 (.inl rfl)
    rw [Real.rpow_zero, mul_one] at ht
    exact Pair.mono ((spin_mixing_iff ν lf lh _).mp ht) (root_cost hA hD hc hdn)
  · intro F G H J hf hg hh hj
    obtain ⟨S, hS, lf, lg⟩ := hf.merge hg
    obtain ⟨T, hT, lh, lj⟩ := hh.merge hj
    have hm := hdet (translationSite (a n) o) _ _ hi hs₂ S T
      (support_inner ha hU hS) (support_outer ha hV hT) F G H J lf lg lh lj
    exact Minor.mono hm (minor_cost hB hζ he
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (div_nonneg hr.le hR.le)
      (div_nonneg (density_pos ν ho).le (density_pos ν hi).le) hk.le hy hdn)

end UniqueCFT.Signed

end
