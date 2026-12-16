module

public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! The unit square is a fundamental domain for the embedded integer plane.
The orientation and the displacement in the square are independent. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open MeasureTheory Set
open scoped Pointwise

/-- Integer coordinates on the zero-time plane. -/
abbrev Site := Fin 2 → ℤ

/-- The square lattice with unit spacing in Euclidean coordinates. -/
def embed : Site →+ ℂ where
  toFun i := i 0 + i 1 * Complex.I
  map_zero' := by simp
  map_add' i j := by simp [add_mul]; abel

@[simp] theorem embed_re (i : Site) : (embed i).re = (i 0 : ℝ) := by simp [embed]
@[simp] theorem embed_im (i : Site) : (embed i).im = (i 1 : ℝ) := by simp [embed]

theorem embed_injective : Function.Injective embed := by
  intro i j h
  funext k
  fin_cases k
  · simpa using congrArg Complex.re h
  · simpa using congrArg Complex.im h

/-- Half-open displacement square. -/
def cell : Set ℂ :=
  Complex.measurableEquivRealProd ⁻¹' (Ico 0 1 ×ˢ Ico 0 1)

theorem mem_cell (z : ℂ) : z ∈ cell ↔ z.re ∈ Ico 0 1 ∧ z.im ∈ Ico 0 1 := Iff.rfl

theorem measurableSet_cell : MeasurableSet cell :=
  (measurableSet_Ico.prod measurableSet_Ico).preimage Complex.measurableEquivRealProd.measurable

@[simp] theorem volume_cell : volume cell = 1 := by
  rw [cell, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod]
  simp [Real.volume_Ico]

theorem norm_le_two_of_mem_cell {z : ℂ} (hz : z ∈ cell) : ‖z‖ ≤ 2 := by
  obtain ⟨⟨hx,hx'⟩,hy,hy'⟩ := (mem_cell z).mp hz
  apply (Complex.norm_le_abs_re_add_abs_im z).trans
  rw [abs_of_nonneg hx, abs_of_nonneg hy]
  linarith

private def coordEquiv : Site ≃ embed.range :=
  (AddMonoidHom.ofInjective embed_injective).toEquiv

private instance : Countable embed.range :=
  Countable.of_equiv Site coordEquiv

private theorem shift_mem_cell (z : ℂ) (i : Site) :
    embed i + z ∈ cell ↔ i = ![-⌊z.re⌋, -⌊z.im⌋] := by
  rw [mem_cell, ← Int.floor_eq_zero_iff, ← Int.floor_eq_zero_iff]
  simp only [Complex.add_re, Complex.add_im, embed_re, embed_im,
    Int.floor_intCast_add, add_eq_zero_iff_eq_neg]
  constructor
  · rintro ⟨h₁,h₂⟩
    funext k
    fin_cases k
    · exact h₁
    · exact h₂
  · rintro rfl
    exact ⟨rfl,rfl⟩

private theorem fundamental : IsAddFundamentalDomain embed.range cell volume := by
  apply IsAddFundamentalDomain.mk' measurableSet_cell.nullMeasurableSet
  intro z
  refine ⟨coordEquiv ![-⌊z.re⌋, -⌊z.im⌋], (shift_mem_cell z _).mpr rfl, ?_⟩
  intro g
  obtain ⟨i,rfl⟩ := coordEquiv.surjective g
  exact fun hi => congrArg coordEquiv ((shift_mem_cell z i).mp hi)

/-- Translating the integration cell does not change a periodic average. -/
theorem integral_cell_add (f : ℂ → ℝ) (v : ℂ)
    (hf : ∀ (i : Site) (z : ℂ), f (embed i + z) = f z) :
    (∫ z in cell, f (v + z)) = ∫ z in cell, f z := by
  rw [← (measurePreserving_add_left volume v).setIntegral_image_emb
    (measurableEmbedding_addLeft v) f cell]
  apply (fundamental.vadd_of_comm v).setIntegral_eq fundamental
  intro g z
  obtain ⟨i,rfl⟩ := coordEquiv.surjective g
  exact hf i z

/-- Unfold the integral over one lattice cell into the Euclidean plane. -/
theorem integral_eq_tsum_cell {f : ℂ → ℝ} (hf : Integrable f) :
    (∫ z, f z) = ∑' i : Site, ∫ z in cell, f (embed i + z) := by
  rw [fundamental.integral_eq_tsum'' f hf, ← coordEquiv.tsum_eq]
  rfl

/-- A uniformly random orientation. -/
def orientation : Measure Circle := Measure.haarMeasure ⊤
deriving Measure.IsHaarMeasure

instance : IsProbabilityMeasure orientation :=
  IsProbabilityMeasure.mk Measure.haarMeasure_self

/-- A uniformly random displacement in lattice coordinates. -/
def displacement : Measure ℂ := volume.restrict cell

instance : IsProbabilityMeasure displacement :=
  ⟨by simp [displacement]⟩

/-- Law of the orientation and lattice-cell displacement. -/
def law : Measure (Circle × ℂ) := orientation.prod displacement

instance : IsProbabilityMeasure law :=
  inferInstanceAs (IsProbabilityMeasure (orientation.prod displacement))

end UniqueCFT.Entropy.Sweep
end
