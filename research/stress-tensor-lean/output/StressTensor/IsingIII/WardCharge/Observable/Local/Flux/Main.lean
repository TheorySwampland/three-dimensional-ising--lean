module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Flux.Slot

/-! The negative flux through a physical sphere is the sum of the
single-insertion charges of the enclosed points. The sum is empty when
there are no enclosed points, also for the empty configuration. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Flux

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ContDiff

variable {P : Set (Point 2)} {J : Current} {r : ℝ} {m : ℕ} {x : Config 2 m}

private theorem compact_sum (f : Fin m → RealTest) (hc : ∀ i, HasCompactSupport ⇑(f i))
    (s : Finset (Fin m)) : HasCompactSupport ⇑(∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact HasCompactSupport.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hc i).add ih

theorem charge_sum (J : Current) (f : Fin m → RealTest) (s : Finset (Fin m))
    (hi : ∀ i ∈ s, Integrable (density J (f i)) volume) :
    charge J (∑ i ∈ s, f i) = ∑ i ∈ s, charge J (f i) := by
  have he (u : Point 2) : density J (∑ i ∈ s, f i) u = ∑ i ∈ s, density J (f i) u := by
    simp only [density, partialTest, map_sum, sum_apply, Complex.ofReal_sum, Finset.sum_mul]
    exact Finset.sum_comm
  unfold charge
  simp_rw [he]
  exact integral_finsetSum s hi

/-- A finite separated configuration may have arbitrarily many points
on either side of the sphere. No common time ordering is required. -/
theorem sphere_sum (hJ : regular (Set.range x) J) (hx : Function.Injective x)
    (o : Point 2) (hr : 0 < r) (hs : ∀ i, radius (x i - o) ≠ r) :
    Integrable (sphereFlux J o r) Surface.area ∧
      sphereCharge J o r = ∑ i, if radius (x i - o) < r then slotCharge J x i else 0 := by
  let s := Finset.univ.filter (fun i => radius (x i - o) < r)
  have hh := compact_sum _ (slot_compact x) s
  have hχ : ∀ p ∈ Set.range x, ((∑ i ∈ s, slotTest x i : RealTest) : Point 2 → ℝ)
      =ᶠ[𝓝 p] fun _ => Surface.inside o r p := by
    rintro _ ⟨j, rfl⟩
    have he : ∀ᶠ u in 𝓝 (x j), ∀ i, slotTest x i u = if i = j then 1 else 0 :=
      eventually_all.mpr fun i => slot_germ hx i j
    filter_upwards [he] with u hu
    rw [sum_apply]
    simp [hu, s, Surface.inside]
  have hp : ∀ p ∈ Set.range x, radius (p - o) ≠ r := by
    rintro _ ⟨i, rfl⟩
    exact hs i
  obtain ⟨hi, he⟩ := sphere_charge hJ (Set.finite_range x) o hr hp hh hχ
  have hd (i : Fin m) : Integrable (density J (slotTest x i)) volume := by
    refine density_integrable hJ (slot_compact x i) ?_
    rintro _ ⟨j, rfl⟩
    exact ⟨_, slot_germ hx i j⟩
  refine ⟨hi, he.trans ?_⟩
  rw [charge_sum J (slotTest x) s (fun i _ => hd i)]
  exact Finset.sum_filter (s := Finset.univ) (fun i => radius (x i - o) < r)
    (slotCharge J x)

/-- The empty interior has zero flux, without choosing any point or
indexing the exterior singularities. -/
theorem sphere_empty (hJ : regular P J) (hp : P.Finite) (o : Point 2) (hr : 0 < r)
    (hs : ∀ p ∈ P, r < radius (p - o)) :
    Integrable (sphereFlux J o r) Surface.area ∧ sphereCharge J o r = 0 := by
  have hχ : ∀ p ∈ P, ((0 : RealTest) : Point 2 → ℝ) =ᶠ[𝓝 p] fun _ => Surface.inside o r p := by
    intro p h
    rw [Surface.inside, ite_eq_right (hs p h).not_gt]
    exact EventuallyEq.rfl
  obtain ⟨hi, he⟩ := sphere_charge hJ hp o hr (fun p h => (hs p h).ne')
    (χ := 0) HasCompactSupport.zero hχ
  exact ⟨hi, he.trans (charge_zero hJ HasCompactSupport.zero (fun _ _ => EventuallyEq.rfl))⟩

end StressTensor.IsingIII.WardCharge.Observable.Local.Flux
end
