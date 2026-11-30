module

public import NonzeroQFT.InsertionActual
public import NonzeroQFT.AngularMiddleGeometry
public import NonzeroQFT.AngularMiddleLimit
public import NonzeroQFT.AngularMiddleSpectrum
public import NonzeroQFT.InsertionRealFrame

/-! The two middle spectral insertions recover the real full moment of an ordered split. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open OsterwalderSchraderAxiom NonzeroQFT Filter Set
open scoped Topology InnerProductSpace

/-- On real point words, the outer shifts are absorbed into the endpoints. The two
spectral cutoffs then converge strongly on their respective endpoint words, where the
unbounded insertion is represented by its first point orbit. The central translation
pairs the resulting point words to the original full physical density. -/
theorem tendsto_angularInsertion_real_fullMoment
    {μ : FieldLaw} (hT : TranslationInvariantMoments μ) {M : MomentDistribution}
    (hM : RepresentsFieldMoments μ M)
    (hK : HasMeasurableSeparatedDensity M (separatedMollifiedDensity μ))
    (hcont : ∀ n, ContinuousOn (separatedMollifiedDensity μ n) {x | Function.Injective x})
    {i j : Fin 3} (OS : Datum μ (coordinateFieldMirror i)) {t : ℝ} (ht : 0 < t)
    (A : PointInsertion OS hM hK hcont ht) {k : ℕ} (D : AngularOrderedSplit k) (α : ℝ)
    (hL : ∀ a, 0 < D.linkedLeft i j α t a i) (hLi : Function.Injective (D.linkedLeft i j α t))
    (hR : ∀ a, 0 < D.linkedRight i j α t a i) (hRi : Function.Injective (D.linkedRight i j α t))
    (hfull : Function.Injective ((D.rotate i j α).reconstruct i))
    (hgap : t ≤ D.linkAt i j α 1 i)
    (v w : ℂ → Hilbert OS) (Q₁ Q₂ Q₃ : ℂ → Hilbert OS →L[ℂ] Hilbert OS)
    (hv : IsPointWord OS (D.linkedLeft i j α t) ((Q₁ α).adjoint (v (-α))))
    (hw : IsPointWord OS (D.linkedRight i j α t) (Q₃ α (w α)))
    (hQ : ∀ X : Hilbert OS, IsPointWord OS (insertionPointCenters i t 1 (D.linkedRight i j α t)) X →
      IsPointWord OS (fun a => insertionPointCenters i t 1 (D.linkedRight i j α t) a +
        (D.linkAt i j α 1 - t • Pi.single i 1)) (Q₂ α X))
    {I : Type*} {l : Filter I} (R : I → ℝ) (hpos : ∀ b, 0 ≤ R b) (hlim : Tendsto R l atTop) :
    Tendsto (fun b => angularInsertion v w Q₁ Q₂ Q₃ (insertionSpectralCutoff A.selfAdjoint (R b)) α)
      l (𝓝 (mollifiedDensity μ (2*k+2) ((D.rotate i j α).reconstruct i) : ℂ)) := by
  let L := D.linkedLeft i j α t
  let Y := D.linkedRight i j α t
  let Vl := pointOrbit OS hM hK hcont ht L hL hLi
  let Vr := pointOrbit OS hM hK hcont ht Y hR hRi
  have hvl : (Q₁ α).adjoint (v (-α)) = Vl 0 :=
    hv.eq (isPointWord_pointOrbit_zero OS hM hK hcont ht L hL hLi) hL
  have hvr : Q₃ α (w α) = Vr 0 :=
    hw.eq (isPointWord_pointOrbit_zero OS hM hK hcont ht Y hR hRi) hR
  have hl := (A.tendsto_spectralCutoff_pointOrbit L hL hLi 0).comp hlim
  have hr := (A.tendsto_spectralCutoff_pointOrbit Y hR hRi 0).comp hlim
  have hpair := tendsto_angularInsertion_real v w Q₁ Q₂ Q₃
    (fun b => insertionSpectralCutoff A.selfAdjoint (R b))
    (fun b => insertionSpectralCutoff_isSelfAdjoint A.selfAdjoint (hpos b)) α
    (v' := Vl 1) (w' := Vr 1) (by simpa only [hvl,Vl,Function.comp_def,Nat.zero_add] using hl) (by simpa only [hvr,Vr,Function.comp_def,Nat.zero_add] using hr)
  have hwordL := isPointWord_pointOrbit OS hM hK hcont ht L hL hLi 1
  have hwordR := hQ (Vr 1) (isPointWord_pointOrbit OS hM hK hcont ht Y hR hRi 1)
  have hright (a : Fin (1+k)) : 0 < (coordinateFieldMirror i).level
      (insertionPointCenters i t 1 Y a + (D.linkAt i j α 1 - t • Pi.single i 1)) := by
    change 0 < _ + (_ - (t • Pi.single i (1 : ℝ)) i)
    simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    exact add_pos_of_pos_of_nonneg (insertionPointCenters_pos i ht 1 hR a) (sub_nonneg.mpr hgap)
  have hinj := D.middleGramCenters_injective i j α t hfull
  have hgram : inner ℂ (Vl 1) (Q₂ α (Vr 1)) =
      (separatedMollifiedDensity μ _ (D.middleGramCenters i j α t) : ℂ) :=
    inner_of_isPointWord hM hK hwordL hwordR (insertionPointCenters_pos i ht 1 hL) hright hinj
      ((hcont _).continuousAt ((isOpen_setOf_injective_config 2 _).mem_nhds hinj))
  rwa [hgram,separatedMollifiedDensity_of_injective hinj,D.mollifiedDensity_middleGramCenters hT] at hpair

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
end
