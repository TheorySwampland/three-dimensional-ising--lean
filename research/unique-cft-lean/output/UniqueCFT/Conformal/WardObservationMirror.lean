module

public import UniqueCFT.Conformal.ObservationBoundProjection
public import UniqueCFT.Lattice.Observation.CellLocation
import NonzeroQFT.FreeSpin
import NonzeroQFT.SelectionSymmetry

/-! The local reflection acts on the entire spin configuration before
projection to a finite pattern. The given finite site set therefore
need not be invariant under any off-centre reflection. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D Tiling Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit (reflectSite_apply)

/-- The coordinate reflection used for lattice mixing has the same
formula as the integer reflection of the local sampling calculation. -/
theorem siteReflection_eq (o : Site) (i : Fin 3) (x : Site) :
    siteReflection o i x = mirrorIndex i o x := by
  funext k
  rw [siteReflection, reflectSite_apply, Pi.add_apply]
  by_cases h : k = i <;> simp [h, mirrorIndex]
  ring

/-- Exact central site of an aligned cell. -/
theorem sampleSite_gridCenter {N R : ℕ} (hN : 0 < N) (hd : 4 * N ∣ R) (z : Position) :
    sampleSite R (gridCenter N z) = evenIndex (centerLabel N R z.1 z.2) := by
  funext i
  have he : sampleLabel R (gridCenter N z) i = centerLabel N R z.1 z.2 i := by
    rw [sampleLabel, gridCenter, center_alignment hN hd, Int.floor_eq_iff]
    unfold evenIndex
    push_cast
    constructor <;> linarith
  exact congrArg (fun j : ℤ => 2 * j) he

/-- Reflection preserves the expectation of every finite spin reading. -/
theorem integral_comp_reflection (ν : CriticalState) {S : Finset Site}
    {F : SpinConfiguration → ℝ} (hf : SpinLocal S F) (o : Site) (i : Fin 3) :
    (∫ σ, F (σ ∘ siteReflection o i) ∂ν.val.toMeasure) = ∫ σ, F σ ∂ν.val.toMeasure := by
  classical
  let G := fun σ : SpinConfiguration => F (σ ∘ siteReflection o i)
  have hg : SpinLocal (S.image (siteReflection o i)) G :=
    fun σ τ h => hf _ _ fun x hx => h _ (Finset.mem_image_of_mem _ hx)
  have hd : SpinLocal (S.image (siteReflection o i) ∪ S) (fun σ => G σ - F σ) := by
    intro σ τ h
    exact congrArg₂ (· - ·) (hg σ τ (fun x hx => h x (Finset.mem_union_left _ hx)))
      (hf σ τ (fun x hx => h x (Finset.mem_union_right _ hx)))
  have hinv (σ : SpinConfiguration) : (σ ∘ siteReflection o i) ∘ siteReflection o i = σ := by
    funext x
    simp only [Function.comp_apply, siteReflection_eq, mirrorIndex_twice]
  have hz := hd.integral_mirror_odd (o := o) (i := i) ν (by
    intro σ
    rw [show G (σ ∘ siteReflection o i) = F σ by unfold G; rw [hinv], neg_sub])
  rw [integral_sub (hg.integrable ν.val) (hf.integrable ν.val)] at hz
  exact sub_eq_zero.mp hz

/-- It suffices to compare the reflected and original finite marginal
laws. No symmetry condition on the support set S is imposed. -/
theorem measurePreserving_pattern_mirror (ν : CriticalState) (S : Finset Site)
    (o : Site) (i : Fin 3) :
    MeasurePreserving (pattern S ∘ fun σ => σ ∘ siteReflection o i) ν.val.toMeasure
      (finiteLaw (mass ν S)) := by
  let T := fun σ : SpinConfiguration => σ ∘ siteReflection o i
  have ht : Measurable T := Measurable.of_eval fun _ => measurable_pi_apply _
  have h := (measurable_pattern S).comp ht
  refine ⟨h, Measure.ext_of_singleton fun ρ => ?_⟩
  let A := pattern S ⁻¹' {ρ}
  let B := (pattern S ∘ T) ⁻¹' {ρ}
  let f := A.indicator (fun _ => (1 : ℝ))
  have hf : SpinLocal S f := by
    intro σ τ he
    have hs : pattern S σ = pattern S τ := funext fun x => he _ x.property
    simp only [f, A, Set.indicator, Set.mem_preimage, hs]
  have he := integral_comp_reflection ν hf o i
  change (∫ σ, B.indicator (fun _ => (1 : ℝ)) σ ∂ν.val.toMeasure) =
    (∫ σ, A.indicator (fun _ => (1 : ℝ)) σ ∂ν.val.toMeasure) at he
  have ha : MeasurableSet A := measurable_pattern S (measurableSet_singleton _)
  have hb : MeasurableSet B := h (measurableSet_singleton _)
  rw [integral_indicator hb, integral_indicator ha, setIntegral_const, setIntegral_const,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, measureReal_def, measureReal_def] at he
  rw [← (measurePreserving_pattern ν S).map_eq, Measure.map_apply h (measurableSet_singleton _),
    Measure.map_apply (measurable_pattern S) (measurableSet_singleton _)]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp he

/-- Simultaneously flip all spins on the finite support. -/
def flipPattern (S : Finset Site) : Equiv.Perm (Pattern S) where
  toFun ρ x := !ρ x
  invFun ρ x := !ρ x
  left_inv _ := funext fun _ => Bool.not_not _
  right_inv _ := funext fun _ => Bool.not_not _

theorem mass_flipPattern (ν : CriticalState) (S : Finset Site) (ρ : Pattern S) :
    mass ν S (flipPattern S ρ) = mass ν S ρ :=
  ConstructiveQFT.Model.Ising3D.ScalingLimit.IsFreeBoundaryState.measureReal_cylinder_flip
    ν.property S ρ

theorem linear_flipPattern {S : Finset Site} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : ↥S → E) (ρ : Pattern S) :
    Signal.linear v value (flipPattern S ρ) = -Signal.linear v value ρ := by
  have hv (z : ↥S) : value z (flipPattern S ρ) = -value z ρ := by
    change (if !ρ z then (1 : ℝ) else -1) = -(if ρ z then 1 else -1)
    cases ρ z <;> norm_num
  simp only [Signal.linear, hv, neg_smul, Finset.sum_neg_distrib]

end UniqueCFT.Observation.Spin
end
