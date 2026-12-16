module

public import UniqueCFT.Analysis.Signed.Definition
public import UniqueCFT.Lattice.Mirror.Mixing
import NonzeroQFT.SelectionSymmetry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Telescoping the three coordinate inversions turns the mirror-odd
bound into one for an arbitrary reading odd under central inversion.
Each partial inversion preserves locality in the same lattice cube. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial.Gap

open MeasureTheory Mixing Signed
open ConstructiveQFT.Model.Ising3D.ScalingLimit

variable {ν : CriticalState} {r : ℕ} {T : Finset Site}
    {F H : SpinConfiguration → ℝ} {C : ℝ}

def reflect (i : Fin 3) (F : SpinConfiguration → ℝ) (σ : SpinConfiguration) :=
  F (σ ∘ siteReflection 0 i)

def SpinEven (F : SpinConfiguration → ℝ) : Prop :=
  ∀ σ, F (fun x => !σ x) = F σ

theorem reflect_twice (i : Fin 3) (F : SpinConfiguration → ℝ) :
    reflect i (reflect i F) = F := by
  funext σ
  apply congrArg F
  funext x
  simp only [Function.comp_apply,siteReflection,sub_zero,add_zero]
  congr 1
  funext j
  by_cases h : j = i <;> simp [reflectSite_apply,h]

theorem reflect_all (F : SpinConfiguration → ℝ) :
    reflect 2 (reflect 1 (reflect 0 F)) = fun σ => F (fun x => σ (-x)) := by
  funext σ
  apply congrArg F
  funext x
  simp only [Function.comp_apply,siteReflection,sub_zero,add_zero]
  congr 1
  funext j
  fin_cases j <;> norm_num [reflectSite_apply,Function.update]

theorem reflect_local (hf : SpinLocal (box r) F) (i : Fin 3) :
    SpinLocal (box r) (reflect i F) := by
  intro σ τ h
  refine hf _ _ (fun x hx => h (siteReflection 0 i x) ?_)
  simpa [siteReflection] using (reflectSite_mem_box_iff i r x).mpr hx

theorem SpinEven.reflect (he : SpinEven F) (i : Fin 3) :
    SpinEven (Gap.reflect i F) := fun _ => he _

private theorem sub_local (hf : SpinLocal (box r) F) (i : Fin 3) :
    SpinLocal (box r) (fun σ => F σ - reflect i F σ) :=
  fun σ τ h => congrArg₂ (· - ·) (hf σ τ h) (reflect_local hf i σ τ h)

private theorem sub_odd (F : SpinConfiguration → ℝ) (i : Fin 3) (σ : SpinConfiguration) :
    F (σ ∘ siteReflection 0 i) - reflect i F (σ ∘ siteReflection 0 i) =
      -(F σ - reflect i F σ) := by
  change reflect i F σ - reflect i (reflect i F) σ = _
  rw [reflect_twice,neg_sub]

theorem reflect_integral (ν : CriticalState) (hf : SpinLocal (box r) F) (i : Fin 3) :
    (∫ σ, reflect i F σ ∂ν.val.toMeasure) = ∫ σ, F σ ∂ν.val.toMeasure := by
  have h := (sub_local hf i).integral_mirror_odd ν (sub_odd F i)
  rw [integral_sub (hf.integrable ν.val) ((reflect_local hf i).integrable ν.val)] at h
  exact (sub_eq_zero.mp h).symm

theorem reflect_size (ν : CriticalState) (hf : SpinLocal (box r) F) (i : Fin 3) :
    size ν.val.toMeasure (reflect i F) = size ν.val.toMeasure F :=
  reflect_integral ν hf.abs i

theorem size_sub (ν : CriticalState) (hf : SpinLocal (box r) F) (i : Fin 3) :
    size ν.val.toMeasure (fun σ => F σ - reflect i F σ) ≤ 2 * size ν.val.toMeasure F := by
  have hi := hf.abs.integrable ν.val
  have hj := (reflect_local hf i).abs.integrable ν.val
  refine (integral_mono ((sub_local hf i).abs.integrable ν.val) (hi.add hj)
    (fun σ => abs_sub _ _)).trans_eq ?_
  rw [integral_add' hi hj,two_mul]
  exact congrArg (size ν.val.toMeasure F + ·) (reflect_size ν hf i)

def MirrorEstimate (ν : CriticalState) (r : ℕ) (C : ℝ) (H : SpinConfiguration → ℝ) : Prop :=
  ∀ F, SpinLocal (box r) F → SpinEven F → ∀ i, (∀ σ, F (σ ∘ siteReflection 0 i) = -F σ) →
    Pair ν.val.toMeasure C F H

theorem MirrorEstimate.step (h : MirrorEstimate ν r C H) (hc : 0 ≤ C)
    (hh : SpinLocal T H) (hf : SpinLocal (box r) F) (he : SpinEven F) (i : Fin 3) :
    |cov ν.val.toMeasure F H - cov ν.val.toMeasure (reflect i F) H| ≤
      2 * (C * size ν.val.toMeasure F * size ν.val.toMeasure H) := by
  have he' : SpinEven (fun σ => F σ - reflect i F σ) := by
    intro σ
    exact congrArg₂ (· - ·) (he σ) (he.reflect i σ)
  have h' := h _ (sub_local hf i) he' i (sub_odd F i)
  have ht := reflect_local hf i
  have hz : cov ν.val.toMeasure F H - cov ν.val.toMeasure (reflect i F) H =
      cov ν.val.toMeasure (fun σ => F σ - reflect i F σ) H := by
    simp only [cov,sub_mul]
    rw [integral_sub ((hf.product hh).integrable ν.val) ((ht.product hh).integrable ν.val),
      integral_sub (hf.integrable ν.val) (ht.integrable ν.val)]
    ring
  rw [hz]
  exact le_trans h'
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (size_sub ν hf i) hc)
      (size_nonneg _ H)).trans_eq (by ring))

end UniqueCFT.Radial.Gap
end
