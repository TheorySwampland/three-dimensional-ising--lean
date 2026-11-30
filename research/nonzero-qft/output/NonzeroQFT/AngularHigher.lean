module

public import NonzeroQFT.AngularInduction
public import NonzeroQFT.TwoPointTubeRotation

/-! The two-point base is a theorem. The remaining rotation input starts with the
step from order two to order four. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory Set Function Filter OsterwalderSchraderAxiom

/-- At each selected law, a preceding even rotation identity suffices for the
ordered angular strip estimate at the next even order. -/
def SelectedHigherAngularEstimate (ν : CriticalState) : Prop :=
  ∀ (N : ℕ → ℕ), StrictMono N → (∀ j, 0 < N j) → SusceptibilityRecords ν N →
    ∀ μ : FieldLaw, IsProbeTangent ν selectionProbe (inverseScale N) μ → HasPositiveReflectedPairing μ →
      ∀ k : ℕ, SeparatedKernelPlaneInvariant (mollifiedDensity μ) (2*(k+1)) →
        GenericAngularStripsAt (mollifiedDensity μ) (2*(k+2))

theorem SelectedHigherAngularEstimate.mollified {ν : CriticalState} (h : SelectedHigherAngularEstimate ν) :
    SelectedMollifiedAngularEstimate ν := by
  intro N hN hp hr μ ht hpair
  exact ht.angularGrowth_of_insertion_induction (fun i j hij θ x hx =>
    ht.mollifiedDensity_twoPoint_planeRotation i j hij θ x hx) (h N hN hp hr μ ht hpair)

/-- The former all-order angular hypothesis also implies the higher-order input.
Continuity on the full separated locus upgrades each a.e. rotation to a pointwise
one, which gives constant local angular profiles. -/
theorem SelectedMollifiedAngularEstimate.higher {ν : CriticalState} (h : SelectedMollifiedAngularEstimate ν) :
    SelectedHigherAngularEstimate ν := by
  intro N hN hp hr μ ht hpair k _ i j hij x hx t
  let n := 2*(k+2)
  have hn : 0 < n := by dsimp [n]; omega
  have he : Even n := ⟨k+2, by dsimp [n]; omega⟩
  have hw := (hasFreeBoxWickBound criticalBeta_nonneg).weightedCorrelationGrowth ν N hp
  obtain ⟨l, hl, hle, M, hc⟩ := exists_ultrafilter_cutoffJointConvergence ht.1.1 hw
  let : l.NeBot := hl
  have hconv : CutoffJointConvergenceAlong ν.val selectionProbe (inverseScale N) M l := hc
  have hd := hconv.hasMeasurableSeparatedDensity_orderedMollifiedDensity hle ht
  have hg := h N hN hp hr μ ht hpair
  have hrotate (θ : ℝ) (y : Config 2 n) (hy : Injective y) :
      mollifiedDensity μ n (planeConfigRotation i j hij θ y) = mollifiedDensity μ n y := by
    let R := planeConfigRotation (n := n) i j hij θ
    have ha := hg.ae_planeRotation_invariant hn he i j hij (hd.ae_quarterTurn hconv ht.1.1 n i j hij) θ
    have hrep := orderedMollifiedDensity_ae_eq μ n
    have hreal : (mollifiedDensity μ n ∘ R) =ᵐ[volume] mollifiedDensity μ n := by
      filter_upwards [hrep, (measurePreserving_planeConfigRotation i j hij θ).quasiMeasurePreserving.ae hrep, ha]
        with u h₁ h₂ h₃ using h₂.symm.trans (h₃.trans h₁)
    have hc := ht.continuousOn_mollifiedDensity_of_injective n
    apply eqOn_injective_config_of_ae_eq (f := mollifiedDensity μ n ∘ R)
      (g := mollifiedDensity μ n) _ hc (ae_restrict_of_ae hreal) hy
    exact hc.comp R.continuous.continuousOn (fun _ hu =>
      (rotationPointEquiv _ (planeRotation_orthogonal hij θ)).injective.comp hu)
  have hx' : Injective x := by
    intro a b hab
    by_contra hne
    exact (hx.projection_nonzero hne).elim (fun h => h (congrFun hab i)) (fun h => h (congrFun hab j))
  let c : ℂ := (mollifiedDensity μ n x : ℝ)
  refine ⟨1, ‖c‖, fun _ => c, zero_lt_one, norm_nonneg _, differentiableOn_const _, fun s _ =>
    congrArg Complex.ofReal (hrotate s x hx').symm, fun z _ => ?_⟩
  calc
    ‖c‖ ≤ ‖c‖ * (1+|z.im|) := le_mul_of_one_le_right (norm_nonneg _) (by linarith [abs_nonneg z.im])
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
