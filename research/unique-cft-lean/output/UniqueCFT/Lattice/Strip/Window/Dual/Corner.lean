module

public import UniqueCFT.Lattice.Strip.Window.Dual.Support
public import UniqueCFT.Lattice.Strip.Window.Interior.Actual
public import UniqueCFT.Lattice.Planar.Dual

/-! The real part of a stage has a full symmetric corner. A real
compression is a real multiplier on the corrected exterior, even
though the ambient algebra is complex. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Interior

open Entropy Entropy.Planar MeasureTheory QFTModel.Ising3D
open Coupling (globalGerm localGerm localGerm_le_globalGerm)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

theorem real_reading {f : TemperedField → ℝ} (hf : RecordBound μ.toMeasure globalGerm f) :
    (magnetic μ).Extends hf.op ((magnetic μ).re hf.op) := by
  intro x
  let z := hf.op ((magnetic μ).lift x)
  have hz : ((magnetic μ).proj z).val =ᵐ[μ.toMeasure] fun ω => (z.val ω).re :=
    realProjection_ae globalGerm μ.toMeasure z
  change z = (magnetic μ).lift ((magnetic μ).proj z)
  apply eq_of_ae
  filter_upwards [magnetic_ae ((magnetic μ).proj z), hz,
    hf.op_ae ((magnetic μ).lift x), magnetic_ae x] with ω h₁ h₂ h₃ h₄
  rw [h₁, h₂, show z.val ω = _ from h₃, h₄, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem selfAdjoint_of_real_symbol {u : Planar.Patch} {D : Records μ}
    {X : Op (Space globalGerm μ.toMeasure)}
    {x : Single.Plane μ →L[ℝ] Single.Plane μ}
    (he : (magnetic μ).Extends X x) (hl : D.update u * X = X) (hr : X * D.update u = X)
    (hX : X ∈ D.system.stage u) : IsSelfAdjoint X := by
  let h := D.correction u
  let F := magnetic μ
  have hc : ∀ d ∈ readings globalGerm (localGerm u.coreᶜ) μ.toMeasure, Commute d X :=
    fun _ hd => (VonNeumannAlgebra.mem_commutant_iff.mp
      (h.exterior_commutes (v := localGerm u.window) hd) _ hX).symm
  obtain ⟨hg,hb,hm⟩ := h.recognize hl hr hc
  let z := F.re h.inverse.op (x (F.re h.root.op (Single.one μ)))
  have hz : h.symbol X =ᵐ[μ.toMeasure] (fun ω => (z.val ω : ℂ)) := by
    have h₁ : h.inverse.op (X (h.root.op (vacuum globalGerm μ.toMeasure))) = F.lift z := by
      rw [← magnetic_vacuum, real_reading h.root, he, real_reading h.inverse]
    exact (congrArg (fun v : Space globalGerm μ.toMeasure => (v.val : TemperedField → ℂ))
      h₁).eventuallyEq.trans (magnetic_ae z)
  let d : RecordBound μ.toMeasure globalGerm (fun ω => (h.symbol X ω).re) :=
    ⟨hg.re.mono h.sub, hb.choose, hb.choose_spec.mono fun _ ht =>
      (Complex.abs_re_le_norm _).trans ht⟩
  have hd : mul globalGerm μ.toMeasure (h.symbol X) (hg.mono h.sub) hb = d.op := by
    apply operator_ext
    intro v
    filter_upwards [mul_ae globalGerm μ.toMeasure (h.symbol X) (hg.mono h.sub) hb v,
      d.op_ae v, hz] with ω h₁ h₂ h₃
    exact h₁.trans ((by rw [h₃, Complex.ofReal_re] :
      h.symbol X ω * v.val ω = ((h.symbol X ω).re : ℂ) * v.val ω).trans h₂.symm)
  rw [hm, hd]
  exact (d.selfAdjoint.commute_iff h.selfAdjoint).mp (h.commutes_reading d hg.re)

variable (r : UniqueCFT.Transfer.Realization ν p a μ) (u : Planar.Patch)

/-- The star algebra on the real magnetic sample corresponding to one stage. -/
abbrev realStage : StarSubalgebra ℝ (Single.Plane μ →L[ℝ] Single.Plane μ) :=
  (magnetic μ).restriction ((Records.ofRealization r).system.stage u)

def realCorner : Kosaki.FullCorner (realStage r u) := by
  let D := Records.ofRealization r
  let h := D.correction u
  let F := magnetic μ
  have he : F.Extends (D.update u) (Single.update r u) := Single.update_inclusion r u
  refine ⟨Single.update r u, ⟨_, h.mem_stage, he⟩, F.projection he h.starProjection, ?_, ?_⟩
  · rintro x ⟨X, hX, hx⟩
    have he' := F.mul_extends (F.mul_extends he hx) he
    apply F.selfAdjoint he'
    have hp : D.update u * D.update u = D.update u := h.starProjection.1
    exact selfAdjoint_of_real_symbol (D := D) (u := u) he'
      (by rw [← mul_assoc (D.update u), ← mul_assoc (D.update u), hp])
      (by rw [mul_assoc, hp])
      (mul_mem (mul_mem h.mem_stage hX) h.mem_stage)
  · refine F.total_of_annihilator he (S := readings globalGerm (localGerm u.window)
      μ.toMeasure) ?_ (fun _ ht => h.annihilator_readings (localGerm_le_globalGerm _)
        (D.joined (D.split (ν := ν) r.limit) u) ht)
    intro X hX
    have hmem : X ∈ D.system.stage u := h.reading_mem hX
    obtain ⟨_, hd, _, rfl⟩ := hX
    exact ⟨_, ⟨_, hmem, real_reading hd⟩, real_reading hd⟩

end UniqueCFT.StripWindow.Interior
end
