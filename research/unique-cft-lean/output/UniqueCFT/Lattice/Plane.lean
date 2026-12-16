module

public import UniqueCFT.Lattice.PlaneTranslation
public import UniqueCFT.Entropy.StateSymmetry
public import UniqueCFT.Entropy.StateTrace

/-!
# The zero-time plane of the critical free state

The plane law is the actual spin restriction of the comparator's critical
state. Its local density matrices retain every cylinder probability and
form a translation-covariant, consistent family.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy MeasureTheory QFTModel.Ising3D

/-- Two spatial coordinates on the lattice time slice. -/
abbrev PlaneSite := Fin 2 → ℤ

/-- Embed the zero-time plane with time in the first coordinate. -/
def planeEmbed (u : PlaneSite) : Site := ![0, u 0, u 1]

theorem planeEmbed_injective : Function.Injective planeEmbed := by
  intro u v h
  funext i
  fin_cases i
  · exact congrFun h 1
  · exact congrFun h 2

theorem planeEmbed_add (u v : PlaneSite) : planeEmbed (u + v) = planeEmbed u + planeEmbed v := by
  funext i
  fin_cases i <;> simp [planeEmbed]

/-- Restriction of a bulk configuration to time zero. -/
def planeRead (σ : SpinConfiguration) : PlaneSite → Bool := σ ∘ planeEmbed

theorem measurable_planeRead : Measurable planeRead :=
  Measurable.of_eval fun i => measurable_pi_apply (planeEmbed i)

variable (ν : CriticalState)

/-- The probability distribution of the critical Ising spins at time zero. -/
def planeLaw : ProbabilityMeasure (PlaneSite → Bool) := ν.val.map planeRead

theorem planeLaw_apply {E : Set (PlaneSite → Bool)} (hE : MeasurableSet E) :
    (planeLaw ν).toMeasure.real E = ν.val.toMeasure.real (planeRead ⁻¹' E) := by
  rw [planeLaw, ProbabilityMeasure.toMeasure_map, measureReal_def,
    Measure.map_apply measurable_planeRead hE, measureReal_def]

theorem planeLaw_translation (v : PlaneSite) :
    CylinderInvariant (planeLaw ν) (Equiv.addRight v) := by
  intro s x
  have hm : Measurable (fun ω : PlaneSite → Bool => ω ∘ Equiv.addRight v) :=
    Measurable.of_eval fun i => measurable_pi_apply (i + v)
  rw [planeLaw_apply ν ((measurableSet_cylinder x).preimage hm),
    planeLaw_apply ν (measurableSet_cylinder x)]
  change ν.val.toMeasure.real {σ | (fun i : ↥s => σ (planeEmbed (i.val + v))) = x} =
    ν.val.toMeasure.real {σ | (fun i : ↥s => σ (planeEmbed i.val)) = x}
  simp_rw [planeEmbed_add]
  exact critical_cylinder_translate ν (fun i : ↥s => planeEmbed i.val) (planeEmbed v) x

/-- The local density matrix of the critical time-zero square-root state. -/
def planeDensity (s : Finset PlaneSite) : Matrix (Pattern s) (Pattern s) ℝ :=
  localState (planeLaw ν) s

theorem planeDensity_posSemidef (s : Finset PlaneSite) : (planeDensity ν s).PosSemidef :=
  localState_posSemidef (planeLaw ν) s

theorem planeDensity_trace (s : Finset PlaneSite) : (planeDensity ν s).trace = 1 :=
  localState_trace (planeLaw ν) s

theorem planeDensity_diag {s : Finset PlaneSite} (x : Pattern s) :
    planeDensity ν s x x =
      ν.val.toMeasure.real {σ | (fun i : ↥s => σ (planeEmbed i.val)) = x} := by
  rw [planeDensity, localState_diag, planeLaw_apply ν (measurableSet_cylinder x)]
  rfl

theorem planeDensity_marginal {s t u : Finset PlaneSite}
    (hd : Disjoint s t) (hu : s ∪ t = u) :
    traceRight (Matrix.reindex (split hd hu) (split hd hu) (planeDensity ν u)) =
      planeDensity ν s :=
  traceRight_localState (planeLaw ν) hd hu

theorem planeDensity_translate (v : PlaneSite) (s : Finset PlaneSite) :
    planeDensity ν (s.map (Equiv.addRight v).toEmbedding) =
      Matrix.reindex (relabel (Equiv.addRight v) s) (relabel (Equiv.addRight v) s)
        (planeDensity ν s) :=
  (planeLaw_translation ν v).localState_reindex s

end UniqueCFT
end
