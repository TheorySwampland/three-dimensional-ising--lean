module

public import UniqueCFT.Field.FourPointDefinition
import IsingI.Integrate
import IsingI.OrderedTests
import NonzeroQFT.AngularDensity

/-! The smooth connected kernel of a centered law and its smeared values.
A strictly negative connected moment on separated windows excludes an
identically zero kernel on the configuration space of distinct points. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open MeasureTheory
open scoped ContDiff

variable {μ : FieldLaw} {K : CorrelationKernel}

/-- The connected kernel inherits smoothness away from the diagonals. -/
theorem contDiffOn_fourthKernelDeficit (hK : RepresentsSeparatedMoments μ K) :
    ContDiffOn ℝ ∞ (fourthKernelDeficit K) {x : Config 2 4 | Function.Injective x} := by
  obtain ⟨_, _, hk⟩ := hK
  have hp (i j : Fin 4) (hij : i ≠ j) :
      ContDiffOn ℝ ∞ (fun x : Config 2 4 => K 2 ![x i, x j]) {x | Function.Injective x} := by
    let pair : Config 2 4 → Config 2 2 := fun x => ![x i, x j]
    have hc : ContDiff ℝ ∞ pair := by
      apply contDiff_pi.mpr
      intro k
      fin_cases k
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => Point 2) i).contDiff
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => Point 2) j).contDiff
    exact (hk 2).1.comp hc.contDiffOn (fun _ hx => injective_pair_of_injective hx hij)
  exact ((((hp 0 1 (by decide)).mul (hp 2 3 (by decide))).add
    ((hp 0 2 (by decide)).mul (hp 1 3 (by decide)))).add
    ((hp 0 3 (by decide)).mul (hp 1 2 (by decide)))).sub (hk 4).1

/-- Smearing the separated kernel against four compactly supported tests
with disjoint closed supports gives the exact fourth deficit. -/
theorem fourth_deficit_eq_integral (hK : RepresentsSeparatedMoments μ K)
    (f : Fin 4 → RealTest) (hc : ∀ i, HasCompactSupport (f i : Point 2 → ℝ))
    (hd : Pairwise (fun i j => Disjoint (tsupport (f i : Point 2 → ℝ))
      (tsupport (f j : Point 2 → ℝ)))) :
    fourthMomentDeficit μ f = ∫ x : Config 2 4, fourthKernelDeficit K x * ∏ i, f i (x i) := by
  obtain ⟨M, hm, hk⟩ := hK
  have hrep : ConstructiveQFT.Model.Ising3D.ScalingLimit.RepresentsFieldMoments μ M := hm
  have hden : ConstructiveQFT.Model.Ising3D.ScalingLimit.HasSeparatedMomentDensity M K :=
    fun n _ _ => ⟨(hk n).1.continuousOn, (hk n).2⟩
  exact IsingI.fourthDeficit_eq_integral_of_separated hrep hden f hc hd

/-- The non-Gaussianity witness is an ordinary separated value, even
when the full moment distributions have not been fixed away from it. -/
theorem exists_fourth_kernel_pos_of_negative (hκ : HasNegativeFourthCumulants μ)
    (hK : RepresentsSeparatedMoments μ K) :
    ∃ x : Config 2 4, Function.Injective x ∧ 0 < fourthKernelDeficit K x := by
  obtain ⟨f, hf, hc, _, ho⟩ := IsingI.exists_ordered_tests
  have hd : Pairwise (fun i j => Disjoint (tsupport (f i : Point 2 → ℝ))
      (tsupport (f j : Point 2 → ℝ))) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with h | h
    · exact lt_irrefl _ (ho i j h x x hxi hxj)
    · exact lt_irrefl _ (ho j i h x x hxj hxi)
  have hp : 0 < fourthMomentDeficit μ f := by
    rw [fourthMomentDeficit_eq_neg_cumulant]
    exact neg_pos.mpr (hκ f hf)
  rw [fourth_deficit_eq_integral hK f hc hd] at hp
  by_contra! hn
  apply hp.not_ge
  apply integral_nonpos
  intro x
  by_cases hz : ∏ i, f i (x i) = 0
  · simp [hz]
  have hi : Function.Injective x := by
    intro i j heq
    by_contra hne
    have hs (k) := subset_tsupport (f k : Point 2 → ℝ)
      (Function.mem_support.mpr (Finset.prod_ne_zero_iff.mp hz k (Finset.mem_univ k)))
    exact Set.disjoint_left.mp (hd hne) (hs i) (heq.symm ▸ hs j)
  exact mul_nonpos_of_nonpos_of_nonneg (hn x hi) (Finset.prod_nonneg fun i _ => (hf i).2 _)

end UniqueCFT
end
