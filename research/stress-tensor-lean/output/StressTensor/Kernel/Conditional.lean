module

public import StressTensor.Kernel.Lift

/-! Applying the density comparison to eventually local readings. Early
meshes may be too coarse to separate the supports. No hypotheses on
those mesh values occur in the resulting limit. -/

@[expose] public section
noncomputable section
namespace StressTensor.Kernel

open Filter MeasureTheory Metric QFTInfra.Foundation Submodule
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Kosaki UniqueCFT.Mixing UniqueCFT.Transfer UniqueCFT.Coupling
open KernelScale (space)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {A B : ℕ → Finset Site} {U V : Set (Point 2)} {x : Lp ℝ 2 μ.toMeasure}
    {u : ℕ → Lp ℝ 2 (law μ)} {M : ℝ} {o : ℕ → Site} {z : Point 2} {m t : ℝ}

theorem truncate (r : Realization ν p a μ) (hw : Weak (bulkMap μ) u x)
    (hu : ∀ᶠ n in atTop, ‖u n‖ ≤ M)
    (hl : ∀ᶠ n in atTop, u n ∈ spinSpace (r.measure n) (A n)) :
    ∃ v : ℕ → Lp ℝ 2 (law μ), v =ᶠ[atTop] u ∧ Weak (bulkMap μ) v x ∧
      (∀ n, ‖v n‖ ≤ M) ∧ (∀ n, v n ∈ spinSpace (r.measure n) (A n)) := by
  classical
  let D n := ‖u n‖ ≤ M ∧ u n ∈ spinSpace (r.measure n) (A n)
  let v n := if D n then u n else 0
  have he : v =ᶠ[atTop] u := (hu.and hl).mono fun n h => ite_eq_left h
  refine ⟨v, he, fun w => (hw w).congr' (he.symm.mono fun _ h => congrArg _ h), ?_, ?_⟩
  · intro n
    obtain ⟨k, hk⟩ := hu.exists
    by_cases h : D n
    · simpa only [v, h, ite_true] using h.1
    · simpa only [v, h, ite_false, norm_zero] using (norm_nonneg _).trans hk
  · intro n
    by_cases h : D n
    · simpa only [v, h, ite_true] using h.2
    · simp only [v, h, ite_false, zero_mem]

theorem localization (r : Realization ν p a μ) (hA : Records r A U)
    (hw : Weak (bulkMap μ) u x) (hu : ∀ᶠ n in atTop, ‖u n‖ ≤ M)
    (hl : ∀ᶠ n in atTop, u n ∈ spinSpace (r.measure n) (A n)) :
    x ∈ space μ U := by
  obtain ⟨v, _, hv, hb, he⟩ := truncate r hw hu hl
  exact hv.mem hb he hA

theorem eventual_prediction (r : Realization ν p a μ) (g : RadialGap a A B)
    (hA : Records r A U) (hB : Records r B V)
    (hw : Weak (bulkMap μ) u x) (hu : ∀ᶠ n in atTop, ‖u n‖ ≤ M)
    (hl : ∀ᶠ n in atTop, u n ∈ spinSpace (r.measure n) (A n)) :
    Tendsto (fun n => (spinSpace (r.measure n) (B n)).starProjection (u n)) atTop
      (𝓝 (bulkMap μ ((space μ V).starProjection x))) := by
  obtain ⟨v, eq, hv, hb, he⟩ := truncate r hw hu hl
  exact (strong_prediction r g hA hB hv hb he).congr' (eq.mono fun n h => congrArg _ h)

theorem shell_of_records (r : Realization ν p a μ)
    (ho : Tendsto (fun n => latticePoint (a n) (o n)) atTop (𝓝 z))
    (hm : 0 < m) (ht : m < t)
    (hA : Records r (inner a o m) (ball z m))
    (hB : Records r (outer a o t) {w | t < dist w z})
    (hw : Weak (bulkMap μ) u x) (hu : ∀ᶠ n in atTop, ‖u n‖ ≤ M)
    (hl : ∀ᶠ n in atTop, u n ∈ spinSpace (r.measure n) (inner a o m n)) :
    Tendsto (fun n => (spinSpace (r.measure n)
      (shell (o n) (⌊t / a n⌋₊ + 1))).starProjection (u n))
      atTop (𝓝 (bulkMap μ ((space μ {w | t < dist w z}).starProjection x))) := by
  obtain ⟨g⟩ := gap r.limit.1 ho hm ht
  refine (eventual_prediction r g hA hB hw hu hl).congr' ?_
  filter_upwards [hl] with n hn
  obtain ⟨f, hf⟩ := recordSpace_read (measurable_record (r.measure n) (inner a o m n)) _ hn
  have lt : SpinLocal (inner a o m n) (f ∘ readPattern (inner a o m n)) :=
    fun σ τ h => congrArg f (reads_pattern _ σ τ h)
  exact projection_shell r lt hf (Finset.Subset.refl _) ht.le

end StressTensor.Kernel
end
