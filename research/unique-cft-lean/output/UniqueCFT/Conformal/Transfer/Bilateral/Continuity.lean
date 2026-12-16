module

public import UniqueCFT.Conformal.Transfer.Bilateral.Probe
public import UniqueCFT.Conformal.Transfer.Bilateral.Projection
import Mathlib.Tactic.Ring

/-! For fixed bounded data at one end, insertion of a local L²
representative is continuous in the other end. This suffices to pass
from cylinders to all bounded exterior readings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Interior.Bilateral

open MeasureTheory Coupling QFTInfra.Foundation QFTModel.Ising3D GNS.Spectrum.Wick
open UniqueCFT.Transfer (cylinderSet)
open scoped RealInnerProductSpace

variable {μ : FieldLaw}

def inserted (w F G : Lp ℝ 2 μ.toMeasure) : ℝ :=
  ∫ ω, F ω * w ω * G (timeMirror.sample ω) ∂μ.toMeasure

def EssBounded (u : Lp ℝ 2 μ.toMeasure) : Prop :=
  ∃ C : ℝ, ∀ᵐ ω ∂μ.toMeasure, |u ω| ≤ C

variable (hp : MeasurePreserving timeMirror.sample μ.toMeasure μ.toMeasure)
    (w : Lp ℝ 2 μ.toMeasure) {F G : Lp ℝ 2 μ.toMeasure}

include hp in
theorem inserted_smul (F G : Lp ℝ 2 μ.toMeasure) (s t : ℝ) :
    inserted w (s • F) (t • G) = s * (t * inserted w F G) := by
  rw [inserted,inserted,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul s F, hp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul t G)]
    with ω hf hg
  simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul] at hg
  rw [hf,Pi.smul_apply,smul_eq_mul,hg]
  ring

include hp in
theorem inserted_left (hG : EssBounded G) :
    Continuous (fun F => inserted w F G) := by
  obtain ⟨C,hC⟩ := hG
  have hm := (Lp.aestronglyMeasurable G).comp_quasiMeasurePreserving hp.quasiMeasurePreserving
  have hi : MemLp (fun ω => w ω * G (timeMirror.sample ω)) 2 μ.toMeasure := by
    apply (Lp.memLp w).of_le_mul (c := C) ((Lp.aestronglyMeasurable w).mul hm)
    filter_upwards [hp.quasiMeasurePreserving.ae hC] with ω h
    rw [Pi.mul_apply,Function.comp_apply,norm_mul,Real.norm_eq_abs (G _),mul_comm]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  let v := hi.toLp _
  have he : (fun F => inserted w F G) = fun F => ⟪F,v⟫ := by
    funext F
    rw [inserted,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hi.coeFn_toLp] with ω h
    change v ω = _ at h
    rw [Real.inner_apply,h,mul_assoc]
  rw [he]
  exact continuous_id.inner continuous_const

include hp in
theorem inserted_right (hF : EssBounded F) :
    Continuous (fun G => inserted w F G) := by
  obtain ⟨C,hC⟩ := hF
  have hi : MemLp (fun ω => F ω * w ω) 2 μ.toMeasure := by
    apply (Lp.memLp w).of_le_mul (c := C)
      ((Lp.aestronglyMeasurable F).mul (Lp.aestronglyMeasurable w))
    filter_upwards [hC] with ω h
    rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs (F _)]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  let v := hi.toLp _
  let J := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ timeMirror.sample hp
  have he : (fun G => inserted w F G) = fun G => ⟪v,J G⟫ := by
    funext G
    rw [inserted,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hi.coeFn_toLp,Lp.coeFn_compMeasurePreserving G hp] with ω h h'
    change v ω = _ at h
    change J G ω = G (timeMirror.sample ω) at h'
    rw [Real.inner_apply,h,h']
  rw [he]
  exact continuous_const.inner J.continuous

theorem cylinder_bounded {U : Set (Point 2)} (hF : F ∈ cylinderSet μ U) : EssBounded F := by
  obtain ⟨_,_,_,C,_,_,hb,he⟩ := hF
  refine ⟨C,?_⟩
  filter_upwards [he] with ω h
  rw [h]
  exact hb _

end UniqueCFT.StripWindow.Interior.Bilateral
end
