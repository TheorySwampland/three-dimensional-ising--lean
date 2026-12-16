module

public import UniqueCFT.Conformal.Transfer.Bilateral.Coordinate
import Mathlib.Tactic.Abel

/-! Normal translations of samples and the time reflection on bounded
plane readings. The reflected side can be expressed by a negative
translation of the same reading, even for a germ given only up to null sets. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick.Locality

open MeasureTheory Entropy Entropy.Planar Entropy.Kosaki Coupling
open StripWindow.Interior StripWindow.Interior.Bilateral
open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped InnerProductSpace ComplexConjugate

attribute [local instance] plane_le

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hR : IsWightmanReconstruction μ R)

abbrev tick (s : ℝ) := Coupling.shift (timeShiftVec 2 s)

include hμ in
theorem tick_preserving (s : ℝ) :
    MeasurePreserving (tick s) μ.toMeasure μ.toMeasure :=
  shift_preserving hμ _

theorem compose_shift (u v : Point 2) (ω : TemperedField) :
    Coupling.shift u (Coupling.shift v ω) = Coupling.shift (u+v) ω := by
  ext f
  rw [Coupling.shift_apply,Coupling.shift_apply,Coupling.shift_apply]
  apply congrArg ω
  apply SchwartzMap.ext
  intro x
  simp only [SchwartzMap.compSubConstCLM_apply]
  exact congrArg f (by abel)

theorem tick_add (s t : ℝ) (ω : TemperedField) :
    tick s (tick t ω) = tick (s+t) ω := by
  rw [tick,tick,tick,compose_shift]
  have h : timeShiftVec 2 s + timeShiftVec 2 t = timeShiftVec 2 (s+t) := by
    ext i
    by_cases hi : i = 0 <;> simp [timeShiftVec,hi]
  rw [h]

theorem tick_mirror (s : ℝ) (ω : TemperedField) :
    tick s (timeMirror.sample ω) = timeMirror.sample (tick (-s) ω) := by
  ext f
  rw [tick,tick,Coupling.shift_apply,timeMirror_eval,timeMirror_eval,Coupling.shift_apply]
  apply congrArg ω
  apply SchwartzMap.ext
  intro x
  simp only [reflectTest_apply,SchwartzMap.compSubConstCLM_apply]
  apply congrArg f
  ext i
  by_cases hi : i = 0 <;>
    simp [QFTInfra.OsterwalderSchraderAxiom.timeReflection,hi,timeShiftVec,sub_eq_add_neg,add_comm]

include hμ hR in
theorem plane_reflection {u : Lp ℂ 2 μ.toMeasure} (hu : u ∈ plane μ) :
    ∀ᵐ ω ∂μ.toMeasure, u (timeMirror.sample ω) = u ω := by
  have hθ := timeMirror.preserving hμ
  have he := complex_reflection_fixed hθ
    (fun _ hx => fixed_on_plane hμ (actualPair hR) (partner_spec hR) hx) hu
  have hh : Lp.compMeasurePreservingₗᵢ ℂ timeMirror.sample hθ u =ᵐ[μ.toMeasure]
      u ∘ timeMirror.sample := Lp.coeFn_compMeasurePreserving u hθ
  rw [he] at hh
  exact hh.symm

include hμ hR in
theorem plane_tick_reflection {u : Lp ℂ 2 μ.toMeasure} (hu : u ∈ plane μ) (s : ℝ) :
    ∀ᵐ ω ∂μ.toMeasure, u (tick s (timeMirror.sample ω)) = u (tick (-s) ω) := by
  filter_upwards [(tick_preserving hμ (-s)).quasiMeasurePreserving.ae
    (plane_reflection hμ hR hu)] with ω h
  rwa [tick_mirror]

theorem sample_ae (s : ℝ) (u : Lp ℂ 2 μ.toMeasure) :
    sampleShift hμ s u =ᵐ[μ.toMeasure] fun ω => u (tick s ω) :=
  Lp.coeFn_compMeasurePreserving u (tick_preserving hμ s)

theorem receive_ae (s : ℝ) (x : space R) :
    receiving hμ hR s x =ᵐ[μ.toMeasure] fun ω => (identification hμ hR x).val (tick s ω) :=
  sample_ae hμ s _

theorem shifted_bounded (s : ℝ) {u : Lp ℂ 2 μ.toMeasure} (hu : bounded u) :
    bounded (sampleShift hμ s u) := by
  obtain ⟨C,hC⟩ := hu
  refine ⟨C,?_⟩
  filter_upwards [sample_ae hμ s u,(tick_preserving hμ s).quasiMeasurePreserving.ae hC]
    with ω he hb
  rwa [he]

variable {m : TemperedField → ℝ} (hm : RecordBound μ.toMeasure globalGerm m)

def observation (hm : RecordBound μ.toMeasure globalGerm m) :=
  (hm.op (Planar.vacuum globalGerm μ.toMeasure)).val

theorem observation_mem (hm : RecordBound μ.toMeasure globalGerm m) :
    observation hm ∈ plane μ :=
  (hm.op (Planar.vacuum globalGerm μ.toMeasure)).property

theorem observation_ae (hm : RecordBound μ.toMeasure globalGerm m) :
    observation hm =ᵐ[μ.toMeasure] fun ω => (m ω : ℂ) := by
  filter_upwards [hm.op_ae (Planar.vacuum globalGerm μ.toMeasure),
    vacuum_ae globalGerm μ.toMeasure] with ω h₁ h₂
  rw [observation,h₁,h₂,mul_one]

include hμ hR hm in
theorem reading_reflection (s : ℝ) :
    ∀ᵐ ω ∂μ.toMeasure, m (tick s (timeMirror.sample ω)) = m (tick (-s) ω) := by
  have ht := (tick_preserving hμ s).comp (timeMirror.preserving hμ)
  have hh := tick_preserving hμ (-s)
  filter_upwards [plane_tick_reflection hμ hR (observation_mem hm) s,
    ht.quasiMeasurePreserving.ae_eq_comp (observation_ae hm),
    hh.quasiMeasurePreserving.ae_eq_comp (observation_ae hm)] with ω e b c
  simp only [Function.comp_apply] at b c
  exact Complex.ofReal_injective (b.symm.trans (e.trans c))

end UniqueCFT.GNS.Spectrum.Wick.Locality
end
