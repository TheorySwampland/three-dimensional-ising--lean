module

public import UniqueCFT.Analysis.Rigidity.Gradient.DVR
public import UniqueCFT.Analysis.Rigidity.Arc.Residue

/-! If the denominator stays a nonunit in the affine ratio chart,
there is an injective specialization to a discrete valuation ring
where every numerator is divisible by the denominator. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Gradient

open IsLocalRing Arc

variable {R ι : Type} [CommRing R] [Algebra ℂ R] [IsDomain R]
    [IsNoetherianRing R] [Finite ι] {h : R} {f : ι → R}

theorem bad_chart_injective (hh : h ≠ 0)
    (hn : ¬ IsUnit (algebraMap R (Chart.domain (FractionRing R) f h) h)) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (_ : IsDiscreteValuationRing B)
      (_ : CharZero (ResidueField B)) (φ : R →+* B),
      Function.Injective φ ∧ ¬ IsUnit (φ h) ∧ ∀ i, φ h ∣ φ (f i) := by
  let K := FractionRing R
  let D := Chart.domain K f h
  have : IsNoetherianRing D := Chart.noetherian
  have hi := IsFractionRing.injective R K
  have hz := (map_ne_zero_iff _ hi).mpr hh
  have hu : Function.Injective (algebraMap R D) := fun _ _ he =>
    hi (congrArg (fun z : D => (z : K)) he)
  obtain ⟨B,b,hB,hd,hc,v,hv,hn'⟩ := exists_injective_dvr D _ ((map_ne_zero_iff _ hu).mpr hh) hn
  refine ⟨B,b,hB,hd,hc,v.comp (algebraMap R D),hv.comp hu,hn',fun i => ?_⟩
  refine ⟨v (Chart.coord K f h i),?_⟩
  change v (algebraMap R D (f i)) = v (algebraMap R D h) * _
  rw [Chart.coordinate_eq hz,map_mul]

theorem bad_chart (hh : h ≠ 0)
    (hn : ¬ IsUnit (algebraMap R (Chart.domain (FractionRing R) f h) h)) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (_ : IsDiscreteValuationRing B)
      (_ : CharZero (ResidueField B)) (φ : R →+* B),
      φ h ≠ 0 ∧ ¬ IsUnit (φ h) ∧ ∀ i, φ h ∣ φ (f i) := by
  obtain ⟨B,b,hB,hd,hc,φ,hφ,hx,hf⟩ := bad_chart_injective hh hn
  exact ⟨B,b,hB,hd,hc,φ,(map_ne_zero_iff _ hφ).mpr hh,hx,hf⟩

end UniqueCFT.Rigidity.Gradient
end
