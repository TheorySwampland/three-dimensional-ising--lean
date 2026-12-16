module

public import UniqueCFT.Lattice.Strip.Window.Interior.Actual
public import UniqueCFT.Lattice.Planar.Mixed.Net
import Mathlib.Tactic.Positivity

/-! Real generators for a mixed endpoint. Only field multiplication
is generated on the measured part. Local generation across a removable
frontier then gives every bounded reading of that part. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Mixed

open Entropy Entropy.Planar PulseWord.Algebra QFTModel.Ising3D
open Coupling MeasureTheory Set Metric Interior
open Narrow (CurveCover)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ) {U W : Set ℂ}

def readers (μ : FieldLaw) (W : Set ℂ) : Set (Single.Plane μ →L[ℝ] Single.Plane μ) :=
  {x | ∃ (u : Planar.Patch) (f : TemperedField → ℝ)
      (hf : Measurable[localGerm u.window] f) (hb : ∀ᵐ z ∂μ.toMeasure, |f z| ≤ 1),
      closure u.window ⊆ W ∧ x = Single.reading u hf hb}

def generated (U W : Set ℂ) : StarSubalgebra ℝ (Single.Plane μ →L[ℝ] Single.Plane μ) :=
  Single.Generated r U ⊔ StarAlgebra.adjoin ℝ (readers μ W)

theorem generated_le (U W : Set ℂ) :
    generated r U W ≤ (magnetic μ).restriction ((Records.ofRealization r).mixed U W) := by
  refine sup_le ?_ (StarAlgebra.adjoin_le ?_)
  · intro x hx
    obtain ⟨X,hX,h⟩ := Interior.generated_le r U hx
    exact ⟨X,le_join_left _ _ hX,h⟩
  rintro _ ⟨u,f,hf,hb,hu,rfl⟩
  have hm : AEStronglyMeasurable[localGerm u.window] f μ.toMeasure :=
    hf.stronglyMeasurable.aestronglyMeasurable
  have h : RecordBound μ.toMeasure globalGerm f := ⟨hm.mono (localGerm_le_globalGerm _),1,hb⟩
  have he : f =ᵐ[μ.toMeasure] fun ω => 1 * f ω := .of_forall fun _ => (one_mul _).symm
  have hr : h.op ∈ diagonal μ W :=
    reading_diagonal W ⟨_,h,hm.mono (localGerm_mono (subset_closure.trans hu)),rfl⟩
  refine ⟨h.op,le_join_right _ _ hr,?_⟩
  simpa only [one_smul] using extends_reading u h hf hb he

theorem reading_generated (u : Planar.Patch) (hu : closure u.window ⊆ W)
    {f : TemperedField → ℝ} (hf : RecordBound μ.toMeasure globalGerm f)
    (hm : AEStronglyMeasurable[localGerm u.window] f μ.toMeasure) :
    hf.op ∈ (magnetic μ).hull (generated r U W) := by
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
  have hh : Single.reading u hg hb ∈ generated r U W :=
    (show StarAlgebra.adjoin ℝ (readers μ W) ≤ generated r U W from le_sup_right)
      (StarAlgebra.subset_adjoin ℝ (readers μ W) ⟨u,g,hg,hb,hu,rfl⟩)
  exact (magnetic μ).mem_hull (extends_reading u hf hg hb he) ((generated r U W).smul_mem hh _)

theorem diagonal_hull (ho : IsOpen W) (hc : CurveCover (frontier W)) :
    diagonal μ W ≤ (magnetic μ).hull (generated r U W) := by
  let I := {j : Planar.Patch // closure j.window ⊆ W}
  let M : FieldRecord := ⟨⨆ j : I, localGerm j.val.window, iSup_le fun _ => localGerm_le _⟩
  have hloc : ∀ z ∈ interior W \ frontier W,
      ∃ d : ℝ, 0 < d ∧ localGerm (ball z d) ≤ M.val := by
    intro z hz
    have hm := interior_subset hz.1
    obtain ⟨j,hj,hzj⟩ := Planar.Patch.covers_compact (K := {z}) ho ⟨z,hm⟩
      (singleton_subset_iff.mpr hm) isCompact_singleton
    obtain ⟨d,hd,hw⟩ := Metric.mem_nhds_iff.mp
      (j.open_window.mem_nhds (j.inside (hzj (mem_singleton z))))
    exact ⟨d,hd,(localGerm_mono hw).trans
      (le_iSup (fun k : I => localGerm k.val.window) ⟨j,hj⟩)⟩
  apply algebra_le.mpr
  intro x hx
  refine readings_mem_of_generation (R := fun j : I => localGerm j.val.window)
    (localGerm_le_globalGerm W) (fun _ => localGerm_le_globalGerm _)
    ((locallyGenerated (ν := ν) r.limit).events M hc hc hloc) ?_ x hx
  rintro j _ ⟨f,hf,hm,rfl⟩
  exact reading_generated r j.val j.property hf hm

theorem mixed_hull (ho : IsOpen W) (hc : CurveCover (frontier W)) :
    (Records.ofRealization r).mixed U W ≤ (magnetic μ).hull (generated r U W) := by
  refine join_le.mpr ⟨?_,diagonal_hull r ho hc⟩
  intro T hT
  have ht := (magnetic μ).mem_hull_iff.mp (Interior.net_le r U hT)
  apply (magnetic μ).mem_hull_iff.mpr
  have he : (magnetic μ).extension (Single.Generated r U) ≤
      (magnetic μ).extension (generated r U W) := by
    intro x hx c
    exact (show Single.Generated r U ≤ generated r U W from le_sup_left) (hx c)
  exact Set.centralizer_subset (Set.centralizer_subset he) ht

end UniqueCFT.StripWindow.Mixed
end
