module

public import UniqueCFT.Lattice.Strip.Window.Interior.PlaneForm
public import UniqueCFT.Lattice.Strip.Window.Interior.Density
public import UniqueCFT.Lattice.Strip.Window.Single.Generated
public import UniqueCFT.Lattice.PlaneReferencePatch
import Mathlib.Tactic.Positivity

/-! Real and complex readings on the same magnetic sample. Passing to
a measurable representative and rescaling gives contractive readings
without changing the generated algebra. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Interior

open MeasureTheory Entropy Entropy.Planar QFTModel.Ising3D
open Coupling (globalGerm localGerm localGerm_le_globalGerm)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

def magnetic (μ : FieldLaw) : RealForm (Single.Plane μ) (Space globalGerm μ.toMeasure) :=
  planeForm globalGerm μ.toMeasure

theorem magnetic_ae (x : Single.Plane μ) :
    ((magnetic μ).lift x).val =ᵐ[μ.toMeasure] fun ω => (x.val ω : ℂ) :=
  inclusion_ae globalGerm μ.toMeasure x

theorem magnetic_vacuum (μ : FieldLaw) :
    (magnetic μ).lift (Single.one μ) = vacuum globalGerm μ.toMeasure := by
  apply Subtype.ext
  apply Lp.ext
  have he : (Single.one μ).val =ᵐ[μ.toMeasure] fun _ => (1 : ℝ) :=
    (memLp_const (μ := μ.toMeasure) (p := 2) (1 : ℝ)).coeFn_toLp
  filter_upwards [magnetic_ae (Single.one μ), he, vacuum_ae globalGerm μ.toMeasure]
    with ω h₁ h₂ h₃
  rw [h₁,h₂,h₃,Complex.ofReal_one]

variable {f g : TemperedField → ℝ} (u : Planar.Patch) {U : Set ℂ}

theorem extends_reading (hf : RecordBound μ.toMeasure globalGerm f)
    (hg : Measurable[localGerm u.window] g) (hb : ∀ᵐ ω ∂μ.toMeasure, |g ω| ≤ 1)
    {C : ℝ} (he : f =ᵐ[μ.toMeasure] fun ω => C * g ω) :
    (magnetic μ).Extends hf.op (C • Single.reading u hg hb) := by
  intro x
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [hf.op_ae ((magnetic μ).lift x), magnetic_ae x, he,
    magnetic_ae ((C • Single.reading u hg hb) x),
    Lp.coeFn_smul C (Single.reading u hg hb x).val,
    Single.reading_ae u hg hb x] with ω h₁ h₂ h₃ h₄ h₅ h₆
  refine h₁.trans (Eq.trans ?_ h₄.symm)
  change _ = (↑((C • (Single.reading u hg hb x).val : Lp ℝ 2 μ.toMeasure) ω) : ℂ)
  rw [h₂,h₃,h₅,Pi.smul_apply,smul_eq_mul,h₆,← Complex.ofReal_mul,mul_assoc]

theorem reading_hull (r : UniqueCFT.Transfer.Realization ν p a μ)
    (hu : closure u.window ⊆ U) (hf : RecordBound μ.toMeasure globalGerm f)
    (hm : AEStronglyMeasurable[localGerm u.window] f μ.toMeasure) :
    hf.op ∈ (magnetic μ).hull (Single.Generated r U) := by
  obtain ⟨K,hK⟩ := hf.bound
  let C := |K| + 1
  have hc : 0 < C := by unfold C; positivity
  let g := fun ω => hm.mk f ω / C
  have hg : Measurable[localGerm u.window] g :=
    hm.stronglyMeasurable_mk.measurable.div_const _
  have hb : ∀ᵐ ω ∂μ.toMeasure, |g ω| ≤ 1 := by
    filter_upwards [hm.ae_eq_mk,hK] with ω h₁ h₂
    rw [show g ω = f ω / C from congrArg (· / C) h₁.symm, abs_div, abs_of_pos hc,
      div_le_iff₀ hc, one_mul]
    exact h₂.trans ((le_abs_self K).trans (le_add_of_nonneg_right zero_le_one))
  have he : f =ᵐ[μ.toMeasure] fun ω => C * g ω := by
    filter_upwards [hm.ae_eq_mk] with ω h
    exact h.trans (mul_div_cancel₀ _ hc.ne').symm
  exact (magnetic μ).mem_hull (extends_reading u hf hg hb he)
    ((Single.Generated r U).smul_mem (Single.reading_mem r u hu hg hb) _)

theorem reading_restriction (D : Records μ) (hu : closure u.window ⊆ U)
    (hf : Measurable[localGerm u.window] f) (hb : ∀ᵐ ω ∂μ.toMeasure, |f ω| ≤ 1) :
    Single.reading u hf hb ∈ (magnetic μ).restriction (D.net U) := by
  have hm : AEStronglyMeasurable[localGerm u.window] f μ.toMeasure :=
    hf.stronglyMeasurable.aestronglyMeasurable
  have h : RecordBound μ.toMeasure globalGerm f := ⟨hm.mono (localGerm_le_globalGerm _),1,hb⟩
  have he : f =ᵐ[μ.toMeasure] fun ω => 1 * f ω := .of_forall fun _ => (one_mul _).symm
  refine ⟨h.op,D.system.reading_mem (i := u) hu ⟨_,h,hm,rfl⟩,?_⟩
  simpa only [one_smul] using extends_reading u h hf hb he

end UniqueCFT.StripWindow.Interior
end
