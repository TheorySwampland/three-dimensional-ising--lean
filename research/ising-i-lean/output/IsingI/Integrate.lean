module

public import PositiveFourth.Deficit
public import NonzeroQFT.AngularDensity
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-! Integrating separated moment densities against distinct test functions. -/

@[expose] public section
noncomputable section
namespace IsingI

open ConstructiveQFT.Model.Ising3D.ScalingLimit ConstructiveQFT.OsterwalderSchraderAxiom
open MeasureTheory

/-- Compact disjoint supports make the tensor a valid separated test. -/
theorem mixedMoment_eq_integral_of_separated {μ : FieldLaw} {M : MomentDistribution}
    {K : CorrelationKernel} (hM : RepresentsFieldMoments μ M)
    (hK : HasSeparatedMomentDensity M K) {n : ℕ} (hn : 0 < n) (he : Even n)
    (g : Fin n → RealTest) (hc : ∀ i, HasCompactSupport (g i : Point 2 → ℝ))
    (hd : Pairwise (fun i j => Disjoint (tsupport (g i : Point 2 → ℝ))
      (tsupport (g j : Point 2 → ℝ)))) :
    Integrable (fun x => K n x * ∏ i, g i (x i)) volume ∧
      mixedMoment μ g = ∫ x, K n x * ∏ i, g i (x i) := by
  obtain ⟨_, t, ht, hm⟩ := hM n g
  have hbox := isCompact_univ_pi (fun i => hc i)
  have hsub : tsupport (t : Config 2 n → ℂ) ⊆
      Set.univ.pi (fun i => tsupport (g i : Point 2 → ℝ)) := by
    apply closure_minimal _ hbox.isClosed
    intro x hx i _
    apply subset_tsupport
    intro hi
    apply hx
    rw [ht, Finset.prod_eq_zero (Finset.mem_univ i) hi, Complex.ofReal_zero]
  have htcomp : HasCompactSupport (t : Config 2 n → ℂ) :=
    hbox.of_isClosed_subset (isClosed_tsupport _) hsub
  have htsep : Disjoint (tsupport (t : Config 2 n → ℂ)) (coincidenceLocus 2 n) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨i, j, hij, hxy⟩
    exact Set.disjoint_left.mp (hd hij) (hsub hx i trivial) (hxy.symm ▸ hsub hx j trivial)
  obtain ⟨hi, h⟩ := (hK n hn he).2 t htcomp htsep
  constructor
  · simpa only [ht, ← Complex.ofReal_mul, RCLike.re_eq_complex_re, Complex.ofReal_re]
      using hi.re
  · apply Complex.ofReal_injective
    simpa only [ht, ← Complex.ofReal_mul, integral_complex_ofReal] using hm.symm.trans h

/-- Split a four-point configuration into two pairs in the order given by σ.
The two test factors may be different. -/
private theorem integral_pair_product {F G : Config 2 2 → ℝ}
    (hF : Integrable F volume) (hG : Integrable G volume) (σ : Equiv.Perm (Fin 4)) :
    Integrable (fun x : Config 2 4 =>
      F ![x (σ 0), x (σ 1)] * G ![x (σ 2), x (σ 3)]) volume ∧
    (∫ x : Config 2 4, F ![x (σ 0), x (σ 1)] * G ![x (σ 2), x (σ 3)]) =
      (∫ y, F y) * (∫ z, G z) := by
  let e : Config 2 4 ≃ᵐ Config 2 2 × Config 2 2 :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => Point 2)
      ((finSumFinEquiv (m := 2) (n := 2)).trans σ)).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 => Point 2))
  have he (x : Config 2 4) : e x = (![x (σ 0), x (σ 1)], ![x (σ 2), x (σ 3)]) := by
    apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
  have hp : MeasurePreserving e volume volume :=
    (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 => Point 2)).comp
      (volume_measurePreserving_piCongrLeft (fun _ : Fin 4 => Point 2)
        ((finSumFinEquiv (m := 2) (n := 2)).trans σ)).symm
  have hi := hp.integrable_comp_of_integrable (hF.mul_prod hG)
  have h := (hp.integral_comp' fun y => F y.1 * G y.2).trans (integral_prod_mul F G)
  simpa only [Function.comp_def, he] using And.intro hi h

/-- Smearing the pointwise fourth deficit on separated tests gives exactly
the difference of the three products of second moments and the fourth moment. -/
theorem fourthDeficit_eq_integral_of_separated {μ : FieldLaw} {M : MomentDistribution}
    {K : CorrelationKernel} (hM : RepresentsFieldMoments μ M)
    (hK : HasSeparatedMomentDensity M K) (g : Fin 4 → RealTest)
    (hc : ∀ i, HasCompactSupport (g i : Point 2 → ℝ))
    (hd : Pairwise (fun i j => Disjoint (tsupport (g i : Point 2 → ℝ))
      (tsupport (g j : Point 2 → ℝ)))) :
    fourthDeficit μ g = ∫ x : Config 2 4,
      (K 2 ![x 0, x 1] * K 2 ![x 2, x 3] +
       K 2 ![x 0, x 2] * K 2 ![x 1, x 3] +
       K 2 ![x 0, x 3] * K 2 ![x 1, x 2] - K 4 x) * ∏ i, g i (x i) := by
  let F (i j : Fin 4) (x : Config 2 2) := K 2 x * (g i (x 0) * g j (x 1))
  have hpair (i j : Fin 4) (hij : i ≠ j) :
      Integrable (F i j) volume ∧ mixedMoment μ ![g i, g j] = ∫ x, F i j x := by
    have hc' (k : Fin 2) : HasCompactSupport (![g i, g j] k : Point 2 → ℝ) := by
      fin_cases k
      · exact hc i
      · exact hc j
    have hd' : Pairwise (fun k l : Fin 2 => Disjoint (tsupport (![g i, g j] k : Point 2 → ℝ))
        (tsupport (![g i, g j] l : Point 2 → ℝ))) := by
      intro k l hkl
      fin_cases k <;> fin_cases l
      · exact (hkl rfl).elim
      · exact hd hij
      · exact hd hij.symm
      · exact (hkl rfl).elim
    simpa only [F, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      using mixedMoment_eq_integral_of_separated hM hK (by decide) even_two ![g i, g j] hc' hd'
  have hperm (σ : Equiv.Perm (Fin 4)) :
      Integrable (fun x : Config 2 4 =>
        F (σ 0) (σ 1) ![x (σ 0), x (σ 1)] * F (σ 2) (σ 3) ![x (σ 2), x (σ 3)]) volume ∧
      (∫ x : Config 2 4,
        F (σ 0) (σ 1) ![x (σ 0), x (σ 1)] * F (σ 2) (σ 3) ![x (σ 2), x (σ 3)]) =
      mixedMoment μ ![g (σ 0), g (σ 1)] * mixedMoment μ ![g (σ 2), g (σ 3)] := by
    have ha := hpair (σ 0) (σ 1) (σ.injective.ne (by decide))
    have hb := hpair (σ 2) (σ 3) (σ.injective.ne (by decide))
    obtain ⟨hi, he⟩ := integral_pair_product ha.1 hb.1 σ
    exact ⟨hi, he.trans (congrArg₂ (· * ·) ha.2.symm hb.2.symm)⟩
  have ha := hperm (Equiv.refl _)
  have hb := hperm (Equiv.swap 1 2)
  have hc₃ := hperm ((Equiv.swap 1 2).trans (Equiv.swap 2 3))
  obtain ⟨hi, hm⟩ := mixedMoment_eq_integral_of_separated hM hK (by decide) ⟨2, rfl⟩ g hc hd
  have hab := (integral_add ha.1 hb.1).trans (congrArg₂ (· + ·) ha.2 hb.2)
  have habc := (integral_add (ha.1.add hb.1) hc₃.1).trans (congrArg₂ (· + ·) hab hc₃.2)
  refine Eq.trans ((integral_sub ((ha.1.add hb.1).add hc₃.1) hi).trans
    (congrArg₂ (· - ·) habc hm.symm)).symm ?_
  apply integral_congr_ae
  filter_upwards with x
  change F 0 1 ![x 0, x 1] * F 2 3 ![x 2, x 3] +
    F 0 2 ![x 0, x 2] * F 1 3 ![x 1, x 3] +
    F 0 3 ![x 0, x 3] * F 1 2 ![x 1, x 2] - K 4 x * ∏ i, g i (x i) = _
  simp only [F, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Wick factorization away from collisions forces zero fourth deficit for
every quadruple of compact tests with pairwise disjoint closed supports. -/
theorem fourthDeficit_zero_of_kernel {μ : FieldLaw} {M : MomentDistribution}
    {K : CorrelationKernel} (hM : RepresentsFieldMoments μ M)
    (hK : HasSeparatedMomentDensity M K)
    (hw : ∀ x : Config 2 4, Function.Injective x →
      K 2 ![x 0, x 1] * K 2 ![x 2, x 3] +
      K 2 ![x 0, x 2] * K 2 ![x 1, x 3] +
      K 2 ![x 0, x 3] * K 2 ![x 1, x 2] - K 4 x = 0)
    (g : Fin 4 → RealTest) (hc : ∀ i, HasCompactSupport (g i : Point 2 → ℝ))
    (hd : Pairwise (fun i j => Disjoint (tsupport (g i : Point 2 → ℝ))
      (tsupport (g j : Point 2 → ℝ)))) :
    fourthDeficit μ g = 0 := by
  rw [fourthDeficit_eq_integral_of_separated hM hK g hc hd]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_injective_config 4] with x hx
  rw [hw x hx, zero_mul]
  rfl

end IsingI
end
