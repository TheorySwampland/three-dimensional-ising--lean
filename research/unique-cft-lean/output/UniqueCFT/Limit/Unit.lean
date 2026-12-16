module

public import QFTModel.Ising3D.QuantumFieldTheory.Definition
import IsingI.Units

/-! Passing from estimates on arbitrary positive mesh sequences to a limit
along all positive real spacings. Only the source filter needs a countable
basis. In particular the target need not be a metrizable space of laws. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter MeasureTheory
open scoped Topology
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

/-- A property holding eventually on every vanishing mesh holds eventually
on the whole right neighborhood of zero. -/
theorem eventually_of_vanishing_mesh {P : ℝ → Prop}
    (h : ∀ a : ℕ → ℝ, IsVanishingMesh a → ∀ᶠ j in atTop, P (a j)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), P t := by
  by_contra hbad
  have hf : ∃ᶠ t in 𝓝[>] (0 : ℝ), ¬ P t := not_eventually.mp hbad
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨a, ha, hall⟩ := exists_seq_forall_of_frequently (hf.and_eventually hp)
  have hm : IsVanishingMesh a := ⟨fun j => (hall j).2, ha.mono_right nhdsWithin_le_nhds⟩
  obtain ⟨j, hj⟩ := (h a hm).exists
  exact (hall j).1 hj

/-- Positive vanishing meshes detect convergence to an arbitrary filter. -/
theorem tendsto_of_vanishing_mesh {Y : Type*} {f : ℝ → Y} {l : Filter Y}
    (h : ∀ a : ℕ → ℝ, IsVanishingMesh a → Tendsto (fun j => f (a j)) atTop l) :
    Tendsto f (𝓝[>] 0) l := by
  refine tendsto_def.mpr fun s hs => ?_
  exact eventually_of_vanishing_mesh (P := fun t => f t ∈ s)
    fun a ha => (h a ha).eventually_mem hs

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}

/-- Full weak convergence is preserved on every vanishing mesh, with the
same deterministic field multiplier. -/
theorem weak_limit_along_mesh (h : IsWeakFieldLimit ν (𝓝[>] 0) id z μ)
    {a : ℕ → ℝ} (ha : IsVanishingMesh a) : IsWeakFieldLimit ν atTop a z μ := by
  have ht : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha.2, Eventually.of_forall ha.1⟩
  exact ⟨ht.eventually h.1, h.2.comp ht⟩

/-- For the critical magnetization, convergence in law to any nonzero law
on the full mesh implies convergence of every mixed moment on the full
mesh. The integrability threshold may depend on the tests and their order. -/
theorem full_field_limit_of_weak (h : IsWeakFieldLimit ν (𝓝[>] 0) id z μ)
    (hn : IsNonzeroLaw μ) : IsFieldLimit ν (𝓝[>] 0) id z μ := by
  have hseq (a : ℕ → ℝ) (ha : IsVanishingMesh a) : IsFieldLimit ν atTop a z μ :=
    (IsingI.reduce_units ha (weak_limit_along_mesh h ha) hn).1
  refine ⟨h, fun n f => ?_⟩
  obtain ⟨a, _, hp, hz⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  exact ⟨((hseq a ⟨hp, hz⟩).2 n f).1,
    eventually_of_vanishing_mesh fun b hb => ((hseq b hb).2 n f).2.1,
    tendsto_of_vanishing_mesh fun b hb => ((hseq b hb).2 n f).2.2⟩

/-- The positive unit measured by any probe is its standard deviation in
the limiting law. No regular-variation hypothesis enters this comparison. -/
theorem full_weak_limit_scale (h : IsWeakFieldLimit ν (𝓝[>] 0) id z μ)
    (hn : IsNonzeroLaw μ) (q : NormalizationTest) :
    0 < Real.sqrt (∫ ω : TemperedField, (ω q.test) ^ 2 ∂μ.toMeasure) ∧
    Tendsto (fun a => (z a : ℝ) * normalization ν q a) (𝓝[>] 0)
      (𝓝 (Real.sqrt (∫ ω : TemperedField, (ω q.test) ^ 2 ∂μ.toMeasure))) := by
  obtain ⟨a, _, hp, hz⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have ha : IsVanishingMesh a := ⟨hp, hz⟩
  exact ⟨(IsingI.weak_limit_scale ha (weak_limit_along_mesh h ha) hn q).1,
    tendsto_of_vanishing_mesh fun b hb =>
      (IsingI.weak_limit_scale hb (weak_limit_along_mesh h hb) hn q).2⟩

end UniqueCFT
end
