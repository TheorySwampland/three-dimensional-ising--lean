module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Flux.Sphere
import StressTensor.IsingIII.WardCharge.Surface.Boundary

/-! One compact test singles out any insertion of a separated configuration.
The charge is independent of its shape and can also be read on any sphere
enclosing just that insertion. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Flux

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ContDiff

variable {m : ℕ} {x : Config 2 m} {J : Current} {χ : RealTest} {r : ℝ}

theorem exists_slot (x : Config 2 m) (i : Fin m) :
    ∃ χ : RealTest, HasCompactSupport ⇑χ ∧
      ((χ : Point 2 → ℝ) =ᶠ[𝓝 (x i)] fun _ => 1) ∧
      ∀ j, x j ≠ x i → (χ : Point 2 → ℝ) =ᶠ[𝓝 (x j)] fun _ => 0 := by
  let U := (Set.range x \ {x i})ᶜ
  have ho : IsOpen U :=
    (Set.finite_range x).sdiff.isClosed.isOpen_compl
  have hs : {x i} ⊆ U := Set.singleton_subset_iff.mpr fun h => h.2 rfl
  obtain ⟨χ, hc, hu, he⟩ := Surface.compact_plateau isCompact_singleton ho hs
  refine ⟨χ, hc, he _ rfl, fun j hj => ?_⟩
  exact notMem_tsupport_iff_eventuallyEq.mp fun h => hu h ⟨Set.mem_range_self j, hj⟩

def slotTest (x : Config 2 m) (i : Fin m) : RealTest := (exists_slot x i).choose

def slotCharge (J : Current) (x : Config 2 m) (i : Fin m) : ℂ :=
  charge J (slotTest x i)

theorem slot_compact (x : Config 2 m) (i : Fin m) :
    HasCompactSupport ⇑(slotTest x i) := (exists_slot x i).choose_spec.1

theorem slot_germ (hx : Function.Injective x) (i j : Fin m) :
    (slotTest x i : Point 2 → ℝ) =ᶠ[𝓝 (x j)] fun _ => if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    simp only [ite_true]
    exact (exists_slot x i).choose_spec.2.1
  simp only [ite_eq_right h]
  exact (exists_slot x i).choose_spec.2.2 j (fun he => h (hx he.symm))

theorem slot_eq (hJ : regular (Set.range x) J) (hx : Function.Injective x)
    (i : Fin m) (hc : HasCompactSupport ⇑χ)
    (he : ∀ j, (χ : Point 2 → ℝ) =ᶠ[𝓝 (x j)] fun _ => if i = j then 1 else 0) :
    slotCharge J x i = charge J χ := by
  refine charge_congr hJ (slot_compact x i) hc ?_ ?_
  · rintro _ ⟨j, rfl⟩
    exact ⟨_, slot_germ hx i j⟩
  · rintro _ ⟨j, rfl⟩
    exact (slot_germ hx i j).trans (he j).symm

/-- The center need not coincide with the isolated insertion. -/
theorem sphere_single (hJ : regular (Set.range x) J) (hx : Function.Injective x)
    (i : Fin m) (o : Point 2) (hr : 0 < r) (hi : radius (x i - o) < r)
    (ho : ∀ j, j ≠ i → r < radius (x j - o)) :
    Integrable (sphereFlux J o r) Surface.area ∧ sphereCharge J o r = slotCharge J x i := by
  refine sphere_charge hJ (Set.finite_range x) o hr ?_ (slot_compact x i) ?_
  · rintro _ ⟨j, rfl⟩
    by_cases hj : j = i
    · exact hj.symm ▸ hi.ne
    exact (ho j hj).ne'
  · rintro _ ⟨j, rfl⟩
    have he : Surface.inside o r (x j) = if i = j then 1 else 0 := by
      by_cases hj : i = j
      · subst j
        simp [Surface.inside, hi]
      rw [Surface.inside, ite_eq_right (ho j (Ne.symm hj)).not_gt, ite_eq_right hj]
    rw [he]
    exact slot_germ hx i j

end StressTensor.IsingIII.WardCharge.Observable.Local.Flux
end
