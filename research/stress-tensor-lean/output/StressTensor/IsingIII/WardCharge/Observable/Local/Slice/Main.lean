module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Slice.Reading
public import StressTensor.IsingIII.WardCharge.Observable.Local.Slice.Regular
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIHolomorphicSmearing

/-! Holomorphic time dependence after smearing the spatial variables.
One disk works for all compact spatial tests and entire coefficients. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Slice

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTInfra.Foundation.Tube OPE.Buffered.Tube
open UniqueCFT.Diamond.Domain.Magnetic
open Plane (Place)
open scoped Topology

variable {n : ℕ} {Λ : Type*} {i : Fin n} {z : Position n} {r : ℝ}

open OSReconstruction.OSIIChapterVI (differentiableOn_integral_of_compact_domination)

/-- On each compact time set, a common spatial support gives an
integrable majorant without a growth assumption on the coefficient. -/
private theorem compact_integral {U : Set ℂ} (ho : IsOpen U) {F : ℂ → Place → ℂ}
    (hc : ContinuousOn (fun p : ℂ × Place => F p.1 p.2) (U ×ˢ Set.univ))
    (hd : ∀ y : Place, DifferentiableOn ℂ (fun q => F q y) U)
    {K : Set Place} (hK : IsCompact K) (hz : ∀ q ∈ U, ∀ y ∉ K, F q y = 0) :
    (∀ q ∈ U, Integrable (F q) volume) ∧
      DifferentiableOn ℂ (fun q => ∫ y, F q y) U := by
  constructor
  · intro q hq
    have h : Continuous (F q) :=
      hc.comp_continuous (.prodMk_right q) (fun _ => ⟨hq, Set.mem_univ _⟩)
    exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
      hK fun {y} hy => by_contra fun hn => hy (hz q hq y hn))
  let V := (fun z : Fin 1 → ℂ => z 0) ⁻¹' U
  let G := fun (z : Fin 1 → ℂ) y => F (z 0) y
  have hv : IsOpen V := ho.preimage (continuous_apply 0)
  have hg : ContinuousOn (fun p : (Fin 1 → ℂ) × Place => G p.1 p.2) (V ×ˢ Set.univ) :=
    hc.comp (f := fun p : (Fin 1 → ℂ) × Place => (p.1 0,p.2))
      (((continuous_apply 0).comp continuous_fst).prodMk continuous_snd).continuousOn
      (fun _ h => ⟨h.1,h.2⟩)
  have hd' (y : Place) : DifferentiableOn ℂ (fun z => G z y) V :=
    (hd y).comp (differentiable_apply 0).differentiableOn (fun _ h => h)
  have hb (L : Set (Fin 1 → ℂ)) (hL : IsCompact L) (h : L ⊆ V) :
      ∃ g : Place → ℝ, Integrable g volume ∧ ∀ z ∈ L, ∀ y, ‖G z y‖ ≤ g y := by
    obtain ⟨C,hC⟩ := (hL.prod hK).exists_bound_of_continuousOn
      (hg.mono (Set.prod_mono h (Set.subset_univ _)))
    have hi : IntegrableOn (fun _ : Place => C) K volume :=
      continuousOn_const.integrableOn_compact hK
    refine ⟨_, hi.integrable_indicator hK.isClosed.measurableSet, fun z hzL y => ?_⟩
    by_cases hy : y ∈ K
    · rw [Set.indicator_of_mem hy]
      exact hC (z,y) ⟨hzL,hy⟩
    rw [Set.indicator_of_notMem hy, show G z y = 0 from hz _ (h hzL) y hy, norm_zero]
  have hI := differentiableOn_integral_of_compact_domination volume hv G hg hd' hb
  have he : Differentiable ℂ (fun q : ℂ => fun _ : Fin 1 => q) :=
    differentiable_pi.mpr fun _ => differentiable_id
  exact hI.comp he.differentiableOn (fun _ h => h)

variable (W : JointDistribution 2 Λ) (l : Fin n → Λ) (a : Λ)

/-- Both conclusions hold on any of the disks supplied by the
geometric insertion lemma. -/
theorem integral_of_admissible (hm : Admissible i z r)
    {η : Current.Space} (hη : HasCompactSupport ⇑η)
    {B : (Fin 3 → ℂ) → ℂ} (hB : Differentiable ℂ B) :
    (∀ q ∈ Side.offAxis r, Integrable (fun y : Place =>
      (η y : ℂ) * B ![q, (y 0 : ℂ), (y 1 : ℂ)] * Bridge.kernel W l a i z q y) volume) ∧
    DifferentiableOn ℂ (fun q => ∫ y : Place,
      (η y : ℂ) * B ![q, (y 0 : ℂ), (y 1 : ℂ)] * Bridge.kernel W l a i z q y)
      (Side.offAxis r) := by
  refine compact_integral (F := fun q y =>
    (η y : ℂ) * B ![q, (y 0 : ℂ), (y 1 : ℂ)] * Bridge.kernel W l a i z q y)
    (Side.isOpen_offAxis r) ?_ ?_ hη ?_
  · intro p hp
    have h₁ : Continuous (fun p : ℂ × Place => (η p.2 : ℂ)) :=
      Complex.continuous_ofReal.comp (η.continuous.comp continuous_snd)
    have h₂ := hB.continuous.comp continuous_displacement
    exact ((h₁.continuousAt.mul h₂.continuousAt).mul
      (kernel_continuousAt W l a hm hp.1 p.2)).continuousWithinAt
  · intro y q hq
    have hd := (hB.comp (differentiable_displacement y)).const_mul (η y : ℂ)
    exact ((hd q).mul (kernel_differentiableAt W l a hm hq y)).differentiableWithinAt
  · intro q _ y hy
    simp [image_eq_zero_of_notMem_tsupport hy]

theorem integral_holomorphic (i : Fin n) (hz : z ∈ forwardTube 2 n) :
    ∃ r : ℝ, 0 < r ∧ ∀ η : Current.Space, HasCompactSupport ⇑η →
      ∀ B : (Fin 3 → ℂ) → ℂ, Differentiable ℂ B →
        (∀ q ∈ Side.offAxis r, Integrable (fun y : Place =>
          (η y : ℂ) * B ![q, (y 0 : ℂ), (y 1 : ℂ)] * Bridge.kernel W l a i z q y) volume) ∧
        DifferentiableOn ℂ (fun q => ∫ y : Place,
          (η y : ℂ) * B ![q, (y 0 : ℂ), (y 1 : ℂ)] * Bridge.kernel W l a i z q y)
          (Side.offAxis r) := by
  obtain ⟨r,hr,hm⟩ := exists_radius i hz
  exact ⟨r,hr,fun _ hη _ hB => integral_of_admissible W l a hm hη hB⟩

#check @integral_of_admissible
#print axioms integral_of_admissible
#check @integral_holomorphic
#print axioms integral_holomorphic

end StressTensor.IsingIII.WardCharge.Observable.Local.Slice
end
