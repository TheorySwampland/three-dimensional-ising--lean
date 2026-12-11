module

public import NonzeroQFT.ContactMeasure
public import NonzeroQFT.HermiteCompactness
import NonzeroQFT.AngularVolume
import NonzeroQFT.RegularityDensity
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-! Detecting a fourth-moment defect away from all coincidence diagonals. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory OsterwalderSchraderAxiom
open scoped Topology

namespace FourthMomentSeparation

/-- Split the four labels into two pairs after a relabelling. -/
private def split (σ : Equiv.Perm (Fin 4)) :
    Config 2 4 ≃ᵐ Config 2 2 × Config 2 2 :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => Point 2)
    ((finSumFinEquiv (m := 2) (n := 2)).trans σ)).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 => Point 2))

private theorem split_apply (σ : Equiv.Perm (Fin 4)) (x : Config 2 4) :
    split σ x = (![x (σ 0), x (σ 1)], ![x (σ 2), x (σ 3)]) := by
  apply Prod.ext <;> funext i <;> fin_cases i <;> rfl

private theorem measurePreserving_split (σ : Equiv.Perm (Fin 4)) :
    MeasurePreserving (split σ) volume volume :=
  (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 => Point 2)).comp
    (volume_measurePreserving_piCongrLeft (fun _ : Fin 4 => Point 2)
      ((finSumFinEquiv (m := 2) (n := 2)).trans σ)).symm

private theorem ae_split {P : Config 2 2 → Prop} (hp : ∀ᵐ y ∂volume, P y)
    (σ : Equiv.Perm (Fin 4)) :
    ∀ᵐ x : Config 2 4 ∂volume, P ![x (σ 0), x (σ 1)] ∧ P ![x (σ 2), x (σ 3)] := by
  have hp' : ∀ᵐ y : Config 2 2 × Config 2 2 ∂volume, P y.1 ∧ P y.2 :=
    (Measure.quasiMeasurePreserving_fst.ae hp).and (Measure.quasiMeasurePreserving_snd.ae hp)
  simpa only [split_apply] using (measurePreserving_split σ).quasiMeasurePreserving.ae hp'

private theorem integral_split {F : Config 2 2 → ℝ} (hF : Integrable F volume)
    (σ : Equiv.Perm (Fin 4)) :
    Integrable (fun x : Config 2 4 =>
      F ![x (σ 0), x (σ 1)] * F ![x (σ 2), x (σ 3)]) volume ∧
    (∫ x : Config 2 4, F ![x (σ 0), x (σ 1)] * F ![x (σ 2), x (σ 3)]) = (∫ y, F y)^2 := by
  have h := measurePreserving_split σ
  have hi := h.integrable_comp_of_integrable (hF.mul_prod hF)
  have he := (h.integral_comp' fun y => F y.1 * F y.2).trans (integral_prod_mul F F)
  simpa only [Function.comp_def, split_apply, pow_two] using And.intro hi he

-- Each permutation places the partner of label zero in the second slot.
private def pair01 : Equiv.Perm (Fin 4) := Equiv.refl _
private def pair02 : Equiv.Perm (Fin 4) := Equiv.swap 1 2
private def pair03 : Equiv.Perm (Fin 4) := (Equiv.swap 1 2).trans (Equiv.swap 2 3)

/-- Excluding the diagonal lets the separated density represent even the tensor
in which all insertions have the same smearing. -/
private theorem self_moment {μ : FieldLaw} {M : MomentDistribution}
    {n : ℕ} {ρ : Measure (Config 2 n)} (hρ : RepresentsJointMeasure M n ρ)
    (hac : ρ.restrict {x | Function.Injective x} ≪ volume)
    (hM : RepresentsFieldMoments μ M) (hcontact : NoDiagonalMass M)
    {f : RealTest} (hf : HasCompactSupport (f : Point 2 → ℝ)) :
    Integrable (fun x => separatedJointDensity ρ x * ∏ i, f (x i)) volume ∧
      mixedMoment μ (fun _ : Fin n => f) = ∫ x, separatedJointDensity ρ x * ∏ i, f (x i) := by
  let : ρ.Regular := hρ.1
  let F (x : Config 2 n) := ∏ i, f (x i)
  have hF : HasCompactSupport F := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_univ_pi fun _ : Fin n => hf)
    intro x hx i _
    apply subset_tsupport
    exact fun hi => hx (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  have hcont : Continuous F :=
    continuous_finsetProd _ fun i _ => f.continuous.comp (continuous_apply i)
  have hi : Integrable F (ρ.restrict {x | Function.Injective x}) :=
    (hcont.integrable_of_hasCompactSupport hF (μ := ρ)).integrableOn
  refine ⟨(integrable_rnDeriv_smul_iff hac).mpr hi, ?_⟩
  obtain ⟨_, t, ht, hm⟩ := hM n (fun _ => f)
  have he : (t : Config 2 n → ℂ) = fun x => (F x : ℂ) := funext ht
  have hc : HasCompactSupport (t : Config 2 n → ℂ) := by
    rw [he]
    exact hF.comp_left Complex.ofReal_zero
  refine Eq.trans ?_ (integral_toReal_rnDeriv_mul (f := F) hac).symm
  rw [hρ.restrict_injective_eq_self hcontact]
  apply Complex.ofReal_injective
  rw [← hm, (hρ.2 t hc).2, he, integral_complex_ofReal]

private theorem eventually_disjoint_bumps {n : ℕ} {x : Config 2 n} (hx : Function.Injective x) :
    ∀ᶠ r : Set.Ioi (0 : ℝ) in atBot, ∀ i j, i ≠ j →
      Disjoint (tsupport (unitBumpTest (x i) r r.2 : Point 2 → ℝ))
        (tsupport (unitBumpTest (x j) r r.2 : Point 2 → ℝ)) := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ h => (h hij).elim
  have hd := dist_pos.mpr (hx.ne hij)
  filter_upwards [tendsto_positiveRadius_atBot.eventually_lt_const (half_pos hd)] with r hr _
  have hsep : (r : ℝ) + r < dist (x i) (x j) := by linarith
  have hsub (k : Fin n) : tsupport (unitBumpTest (x k) r r.2 : Point 2 → ℝ) ⊆
      Metric.closedBall (x k) r :=
    closure_minimal (isUnitBumpAt_unitBumpTest (x k) r r.2).support Metric.isClosed_closedBall
  exact (Metric.closedBall_disjoint_closedBall hsep).mono (hsub i) (hsub j)

/-- A Wick identity on disjoint smooth smearings gives the Wick identity between
the joint densities almost everywhere. -/
private theorem ae_wick {μ : FieldLaw} {K₂ : Config 2 2 → ℝ} {K₄ : Config 2 4 → ℝ}
    (h₂ : ∀ᵐ y ∂volume, Tendsto (fun r : Set.Ioi (0 : ℝ) => mollifiedMoment μ y r r.2)
      atBot (𝓝 (K₂ y)))
    (h₄ : ∀ᵐ x ∂volume, Tendsto (fun r : Set.Ioi (0 : ℝ) => mollifiedMoment μ x r r.2)
      atBot (𝓝 (K₄ x)))
    (hwick : ∀ g : Fin 4 → RealTest, (∀ i, HasCompactSupport (g i : Point 2 → ℝ)) →
      Pairwise (fun i j => Disjoint (tsupport (g i : Point 2 → ℝ)) (tsupport (g j : Point 2 → ℝ))) →
        mixedMoment μ g =
          mixedMoment μ ![g 0, g 1] * mixedMoment μ ![g 2, g 3] +
          mixedMoment μ ![g 0, g 2] * mixedMoment μ ![g 1, g 3] +
          mixedMoment μ ![g 0, g 3] * mixedMoment μ ![g 1, g 2]) :
    ∀ᵐ x ∂volume, K₄ x =
      K₂ ![x 0, x 1] * K₂ ![x 2, x 3] +
      K₂ ![x 0, x 2] * K₂ ![x 1, x 3] +
      K₂ ![x 0, x 3] * K₂ ![x 1, x 2] := by
  filter_upwards [h₄, ae_injective_config 4, ae_split h₂ pair01, ae_split h₂ pair02,
    ae_split h₂ pair03] with x hlim hx ha hb hc
  have h := ((ha.1.mul ha.2).add (hb.1.mul hb.2)).add (hc.1.mul hc.2)
  apply tendsto_nhds_unique hlim
  apply h.congr'
  filter_upwards [eventually_disjoint_bumps hx] with r hr
  simp only [mollifiedMoment, ← unitBumpTest_eq_shiftProbe]
  exact (hwick (fun i => unitBumpTest (x i) r r.2)
    (fun i => (isUnitBumpAt_unitBumpTest _ _ _).hasCompactSupport)
    (fun i j hij => hr i j hij)).symm

/-- For a common smearing the three pairings integrate to the same square. -/
private theorem integral_wick {K₂ : Config 2 2 → ℝ} {K₄ : Config 2 4 → ℝ}
    {f : RealTest} (hi : Integrable (fun x => K₂ x * ∏ i, f (x i)) volume)
    (h : ∀ᵐ x ∂volume, K₄ x =
      K₂ ![x 0, x 1] * K₂ ![x 2, x 3] +
      K₂ ![x 0, x 2] * K₂ ![x 1, x 3] +
      K₂ ![x 0, x 3] * K₂ ![x 1, x 2]) :
    (∫ x, K₄ x * ∏ i, f (x i)) = 3 * (∫ y, K₂ y * ∏ i, f (y i)) ^ 2 := by
  let F (y : Config 2 2) := K₂ y * ∏ i, f (y i)
  have ha := integral_split hi pair01
  have hb := integral_split hi pair02
  have hc := integral_split hi pair03
  have he : (fun x => K₄ x * ∏ i, f (x i)) =ᵐ[volume] fun x =>
      F ![x 0, x 1] * F ![x 2, x 3] +
      F ![x 0, x 2] * F ![x 1, x 3] +
      F ![x 0, x 3] * F ![x 1, x 2] := by
    filter_upwards [h] with x hx
    rw [hx]
    simp only [F, Fin.prod_univ_four, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  refine (integral_congr_ae he).trans ((integral_add (ha.1.add hb.1) hc.1).trans ?_)
  have hab := (integral_add ha.1 hb.1).trans (congrArg₂ (· + ·) ha.2 hb.2)
  exact (congrArg₂ (· + ·) hab hc.2).trans (by ring)

end FourthMomentSeparation

open FourthMomentSeparation in
/-- If one compact smearing has a fourth moment different from the Wick value,
four compact smearings with pairwise disjoint closed supports violate Wick's
identity on the same tangent field. -/
theorem CutoffJointConvergenceAlong.exists_separated_fourth_ne_wick
    {ν : CriticalState} {N : ℕ → ℕ} {μ : FieldLaw} {M : MomentDistribution}
    {l : Filter ℕ} [l.NeBot]
    (hc : CutoffJointConvergenceAlong ν.val selectionProbe (inverseScale N) M l)
    (hle : l ≤ atTop) (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ)
    (hM : RepresentsFieldMoments μ M) (hcontact : NoDiagonalMass M)
    {f : RealTest} (hf : HasCompactSupport (f : Point 2 → ℝ))
    (hne : mixedMoment μ (fun _ : Fin 4 => f) ≠ 3 * (mixedMoment μ (fun _ : Fin 2 => f)) ^ 2) :
    ∃ g : Fin 4 → RealTest, (∀ i, HasCompactSupport (g i : Point 2 → ℝ)) ∧
      Pairwise (fun i j => Disjoint (tsupport (g i : Point 2 → ℝ)) (tsupport (g j : Point 2 → ℝ))) ∧
      mixedMoment μ g ≠
        mixedMoment μ ![g 0, g 1] * mixedMoment μ ![g 2, g 3] +
        mixedMoment μ ![g 0, g 2] * mixedMoment μ ![g 1, g 3] +
        mixedMoment μ ![g 0, g 3] * mixedMoment μ ![g 1, g 2] := by
  by_contra! hwick
  obtain ⟨ρ₂, h₂⟩ := hc.exists_jointMeasure ht.1.1 2
  obtain ⟨ρ₄, h₄⟩ := hc.exists_jointMeasure ht.1.1 4
  have hac₂ := absolutelyContinuous_injective_of_separated_le ρ₂
    (hc.measure_le_on_separated_region hle ht.1 h₂)
  have hac₄ := absolutelyContinuous_injective_of_separated_le ρ₄
    (hc.measure_le_on_separated_region hle ht.1 h₄)
  have hw := ae_wick
    (h₂.ae_tendsto_mollifiedMoment hM hac₂ _ (fun r => r.2) tendsto_positiveRadius_atBot)
    (h₄.ae_tendsto_mollifiedMoment hM hac₄ _ (fun r => r.2) tendsto_positiveRadius_atBot)
    hwick
  obtain ⟨hi, hm₂⟩ := self_moment h₂ hac₂ hM hcontact hf
  obtain ⟨_, hm₄⟩ := self_moment h₄ hac₄ hM hcontact hf
  apply hne
  rw [hm₂, hm₄]
  exact integral_wick hi hw

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
