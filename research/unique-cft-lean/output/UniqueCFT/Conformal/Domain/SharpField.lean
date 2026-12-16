module

public import UniqueCFT.Conformal.Domain.SharpExtension

/-! A symmetric field with a subcritical heat bound. Symmetry already
forces linearity on the positive heat range, and the regularized maps
are bounded even for large heat parameters. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic

open Set GNS.Spectrum
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} {A : E → E}

structure Seed (hU : PositiveSpectrum U) (A : E → E) where
  exponent : ℝ
  constant : ℝ
  subcritical : exponent < 1
  nonneg : 0 ≤ constant
  symmetric : Symmetric (groupHeat hU) A
  bound : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x, ‖A ((groupHeat hU).T s x)‖ ≤ constant * s^(-exponent) * ‖x‖

namespace Seed

variable {hU : PositiveSpectrum U} (F : Seed hU A)

def linear (F : Seed hU A) {s : ℝ} (hs : 0 < s) : E →ₗ[ℂ] E where
  toFun x := A ((groupHeat hU).T s x)
  map_add' x y := by
    apply ext hU
    intro z hz
    rw [← F.symmetric _ hz _ (mem_core _ hs _), inner_add_right,
      ← F.symmetric _ hz _ (mem_core _ hs _), ← F.symmetric _ hz _ (mem_core _ hs _),
      map_add, inner_add_right]
  map_smul' c x := by
    apply ext hU
    intro z hz
    have he : (groupHeat hU).T s (c • x) = c • (groupHeat hU).T s x :=
      (continuation hU (vertical s)).map_smul c x
    rw [← F.symmetric _ hz _ (mem_core _ hs _), he, inner_smul_right,
      inner_smul_right, ← F.symmetric _ hz _ (mem_core _ hs _)]
    rfl

theorem bounded {s : ℝ} (hs : 0 < s) (x : E) :
    ‖A ((groupHeat hU).T s x)‖ ≤ F.constant * (min s 1)^(-F.exponent) * ‖x‖ := by
  have hu : min s 1 ∈ Ioc (0 : ℝ) 1 := ⟨lt_min hs one_pos, min_le_right _ _⟩
  have hv := sub_nonneg.mpr (min_le_left s 1)
  have he : (groupHeat hU).T s x = (groupHeat hU).T (min s 1) ((groupHeat hU).T (s-min s 1) x) := by
    rw [← (groupHeat hU).add _ _ hu.1.le hv, add_sub_cancel]
  rw [he]
  exact (F.bound _ hu _).trans (mul_le_mul_of_nonneg_left
    ((groupHeat hU).contract _ hv _) (mul_nonneg F.nonneg (Real.rpow_pos_of_pos hu.1 _).le))

def continuous (F : Seed hU A) {s : ℝ} (hs : 0 < s) : E →L[ℂ] E :=
  (F.linear hs).mkContinuous _ (F.bounded hs)

include F in
theorem real_linear (s : ℝ) (hs : 0 < s) : ∃ L : E →L[ℝ] E, ∀ x, A ((groupHeat hU).T s x) = L x :=
  ⟨(F.continuous hs).restrictScalars ℝ, fun _ => rfl⟩

def heat (F : Seed hU A) : HeatField (groupHeat hU) F.exponent F.constant where
  value s x := A ((groupHeat hU).T s x)
  sub _ hs x y := (F.linear hs.1).map_sub x y
  step s hs _ x := by rw [(groupHeat hU).add s s hs.le hs.le]
  bound := F.bound

def closed (F : Seed hU A) (hc : SmallCommutator (groupHeat hU) A) :
    ClosedField (groupHeat hU) (extension (groupHeat hU) A) where
  domain := domain (groupHeat hU) A
  closed := by rw [graph_extension]; exact closed_adjoint _ _
  symmetric := symmetric_extension hU F.symmetric hc
  exponent := F.exponent
  constant := F.constant
  subcritical := F.subcritical
  nonneg := F.nonneg
  heat := F.heat
  regular _ ht x := extension_core hU F.symmetric (mem_core _ ht.1 x)

end Seed
end UniqueCFT.Diamond.Domain.Magnetic
end
