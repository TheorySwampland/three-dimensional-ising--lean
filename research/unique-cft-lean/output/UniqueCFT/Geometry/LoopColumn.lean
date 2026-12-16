module

public import UniqueCFT.Geometry.LoopShell
public import UniqueCFT.Geometry.LoopAverage

/-! Testing the moving cap over the common radius and time law.
The physical cutoff may vary across the test. It only has to lie in
the specified window almost everywhere. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open Filter MeasureTheory Real Set

/-- A single mesh, with the same physical test at each fixed angle. -/
structure LoopColumn (Ω X : Type*) [MeasurableSpace Ω] where
  μ : Measure Ω
  s : Ω → LoopSweep X
  good : ∀ᵐ u ∂μ, (s u).Controlled
  integrable : ∀ b ∈ Ioc 0 π, Integrable (fun u => (s u).fixed b) μ
  finite : ∀ b ∈ Ioc 0 π, Integrable (fun u => (s u).shell b) μ

namespace LoopColumn

variable {Ω X : Type*} [MeasurableSpace Ω]

def fixed (q : LoopColumn Ω X) (b : ℝ) : ℝ := ∫ u, (q.s u).fixed b ∂q.μ

def shell (q : LoopColumn Ω X) (b : ℝ) : ℝ := ∫ u, (q.s u).shell b ∂q.μ

theorem mono (q : LoopColumn Ω X) : MonotoneOn q.fixed (Ioc 0 π) := by
  intro a ha b hb hab
  exact integral_mono_ae (q.integrable a ha) (q.integrable b hb)
    (q.good.mono fun _ hu => hu.mono ha hb hab)

theorem increment (q : LoopColumn Ω X) {b : ℝ} (hb : b ∈ Ioc 0 π) :
    q.fixed b - q.fixed (b / 2) ≤ b * q.shell b := by
  have he : b / 2 ∈ Ioc 0 π := ⟨half_pos hb.1, (half_le_self hb.1.le).trans hb.2⟩
  rw [fixed, fixed, shell, ← integral_sub (q.integrable _ hb) (q.integrable _ he),
    ← integral_const_mul]
  exact integral_mono_ae ((q.integrable _ hb).sub (q.integrable _ he))
    ((q.finite b hb).const_mul _) (q.good.mono fun _ hu => hu.increment hb)

/-- The physical reading in the window [η/4,η/3]. An angular
probability average can be included as one coordinate in Ω. -/
def Sample (q : LoopColumn Ω X) (η v : ℝ) : Prop :=
  ∃ f : Ω → ℝ, Tested q.μ f v ∧
    ∀ᵐ u ∂q.μ, ∃ b ∈ Icc (η / 4) (η / 3), f u = (q.s u).fixed b

/-- A loop sweep read at any admissible variable angle automatically
provides the correct integrand for the window test. -/
theorem sample (q : LoopColumn Ω X) {η v : ℝ} {b : Ω → ℝ} (hb : ∀ u, (q.s u).Admissible (b u))
    (hw : ∀ᵐ u ∂q.μ, b u ∈ Icc (η / 4) (η / 3)) (I J H : Ω → ℝ)
    (ht : Tested q.μ (fun u => ((q.s u).read (hb u) (I u) (J u) (H u)).read.transfer) v) :
    q.Sample η v :=
  ⟨_, ht, hw.mono fun u hu => ⟨b u, hu, rfl⟩⟩

theorem Sample.bounds {q : LoopColumn Ω X} {η v : ℝ} (h : q.Sample η v) (he : η ∈ Ioc 0 π) :
    q.fixed (η / 4) ≤ v ∧ v ≤ q.fixed (η / 3) ∧ η / 4 ≤ η / 3 := by
  obtain ⟨f, hf, h⟩ := h
  have ha : η / 4 ∈ Ioc 0 π := ⟨by linarith [he.1], by linarith [he.2, pi_pos]⟩
  have hb : η / 3 ∈ Ioc 0 π := ⟨by linarith [he.1], by linarith [he.2, pi_pos]⟩
  rw [← hf.value]
  refine ⟨integral_mono_ae (q.integrable _ ha) hf.integrable ?_,
    integral_mono_ae hf.integrable (q.integrable _ hb) ?_, by linarith [he.1]⟩
  · filter_upwards [q.good, h] with u hu hv
    obtain ⟨b, hw, hv⟩ := hv
    rw [hv]
    exact hu.mono ha ⟨ha.1.trans_le hw.1, hw.2.trans hb.2⟩ hw.1
  · filter_upwards [q.good, h] with u hu hv
    obtain ⟨b, hw, hv⟩ := hv
    rw [hv]
    exact hu.mono ⟨ha.1.trans_le hw.1, hw.2.trans hb.2⟩ hb hw.2

end LoopColumn
end UniqueCFT.Geometry
end
