module

public import QFTModel.Ising3D.QuantumFieldTheory.Definition
public import IsingI.OrderedTests
import IsingI.Uniqueness
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! On the chamber of strictly increasing positive Euclidean times, the
Wick kernel is the smooth separated representative of the moments of the
same field law. Uniqueness of the full moment distributions identifies
the Wick and field pairings before localization to this chamber. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Tube

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.Foundation.Tube
open QFTInfra.WickRotationReconstruction QFTInfra.OsterwalderSchraderAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology ContDiff

variable {n : ℕ} {F : ComplexConfig 2 n → ℂ} {μ : FieldLaw} {K : CorrelationKernel}

theorem ordered_open (n : ℕ) : IsOpen (orderedPositiveTimeRegion 2 n) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  change ∀ᶠ y in 𝓝 x, ∀ i, 0 < y i 0 ∧ ∀ j, i < j → y i 0 < y j 0
  have hc (i : Fin n) : ContinuousAt (fun y : Config 2 n => y i 0) x :=
    ((continuous_apply (0 : Fin 3)).comp (continuous_apply i)).continuousAt
  refine eventually_all.mpr fun i => ((hc i).eventually (lt_mem_nhds (hx i).1)).and
    (eventually_all.mpr fun j => ?_)
  by_cases hij : i < j
  · filter_upwards [(hc i).eventually_lt (hc j) ((hx i).2 j hij)] with y hy using fun _ => hy
  · exact Eventually.of_forall fun _ h => False.elim (hij h)

theorem ordered_injective {x : Config 2 n} (hx : x ∈ orderedPositiveTimeRegion 2 n) :
    Function.Injective x := by
  have hm : StrictMono (fun i => x i 0) := fun i j hij => (hx i).2 j hij
  exact fun _ _ h => hm.injective (congrFun h 0)

theorem ordered_nonempty (n : ℕ) : (orderedPositiveTimeRegion 2 n).Nonempty := by
  refine ⟨fun i _ => (i.val : ℝ) + 1, fun i => ⟨by positivity, fun j hij => ?_⟩⟩
  exact add_lt_add_left (Nat.cast_lt.mpr hij) _

/-- Wick rotation is real linear on the configuration spaces. -/
def wickLinear (n : ℕ) : Config 2 n →L[ℝ] ComplexConfig 2 n where
  toFun := wickRotate
  map_add' x y := by
    funext i j
    by_cases hj : j = 0 <;> simp [wickRotate, hj, mul_add]
  map_smul' r x := by
    funext i j
    by_cases hj : j = 0 <;> simp [wickRotate, hj, Complex.real_smul]; ring
  cont := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    by_cases hj : j = 0 <;> simp only [wickRotate, hj, ↓reduceIte] <;> fun_prop

theorem wick_eq_on_ordered {E : OS 2 E2.InteriorPositiveTime E4.Schwartz}
    (hE : IsSchwingerFamilyOf μ E) (hK : RepresentsSeparatedMoments μ K)
    (hF : DifferentiableOn ℂ F (forwardTube 2 n))
    (hs : ∀ f : ZeroTest 2 n, E.S n f = ∫ x, F (wickRotate x) * f.val x) :
    Set.EqOn (fun x => F (wickRotate x)) (fun x => (K n x : ℂ))
      (orderedPositiveTimeRegion 2 n) := by
  obtain ⟨M, hM, _, hEM, _⟩ := hE
  obtain ⟨N, hN, hnk⟩ := hK
  have hmn := IsingI.momentDistribution_unique hM hN
  let G := fun x => F (wickRotate x) - (K n x : ℂ)
  have h₁ : ContinuousOn (fun x => F (wickRotate x)) (orderedPositiveTimeRegion 2 n) :=
    hF.continuousOn.comp (wickLinear n).continuous.continuousOn
      fun _ hx => IsingI.wickRotate_mem_forwardTube hx
  have h₂ : ContinuousOn (fun x => (K n x : ℂ)) (orderedPositiveTimeRegion 2 n) :=
    Complex.continuous_ofReal.comp_continuousOn
      ((hnk n).1.continuousOn.mono fun _ hx => ordered_injective hx)
  have hG : ContinuousOn G (orderedPositiveTimeRegion 2 n) := h₁.sub h₂
  apply Measure.eqOn_open_of_ae_eq (μ := volume) _ (ordered_open n) h₁ h₂
  rw [Filter.EventuallyEq, ae_restrict_iff' (ordered_open n).measurableSet]
  refine Eventually.mono (p := fun x => x ∈ orderedPositiveTimeRegion 2 n → G x = 0) ?_
    (fun x hx h => sub_eq_zero.mp (hx h))
  apply (ordered_open n).ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hG.locallyIntegrableOn (ordered_open n).measurableSet)
  intro g hg hc hu
  let t : Test 2 n := SchwartzMap.postcompCLM Complex.ofRealCLM (hc.toSchwartzMap hg)
  have ht : tsupport (t : Config 2 n → ℂ) ⊆ tsupport g :=
    closure_mono fun x hx he => hx (show (g x : ℂ) = 0 by rw [he, Complex.ofReal_zero])
  have htc : HasCompactSupport (t : Config 2 n → ℂ) :=
    IsCompact.of_isClosed_subset hc (isClosed_tsupport _) ht
  have htd : Disjoint (tsupport (t : Config 2 n → ℂ)) (coincidenceLocus 2 n) := by
    apply Set.disjoint_left.mpr
    rintro x hx ⟨i,j,hij,he⟩
    exact hij (ordered_injective (hu (ht hx)) he)
  have hsupp := ht.trans hu
  let T : ZeroTest 2 n := ⟨t, IsingI.vanishesOnDiagonal_of_ordered hsupp⟩
  have hi : Integrable (fun x => F (wickRotate x) * t x) volume := by
    have hi' := ((h₁.mono hsupp).mul t.continuous.continuousOn).integrableOn_compact
      (μ := volume) htc
    exact hi'.integrable_of_forall_notMem_eq_zero fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx]
  obtain ⟨hk, he⟩ := (hnk n).2 t htc htd
  have heq : (∫ x, F (wickRotate x) * t x) = ∫ x, (K n x : ℂ) * t x := by
    exact (hs T).symm.trans ((hEM n T).trans (by rw [hmn]; exact he))
  rw [← sub_eq_zero] at heq
  rw [← integral_sub hi hk] at heq
  refine Eq.trans (integral_congr_ae ?_) heq
  filter_upwards with x
  change g x • (F (wickRotate x) - (K n x : ℂ)) =
    F (wickRotate x) * (g x : ℂ) - (K n x : ℂ) * (g x : ℂ)
  rw [Complex.real_smul, mul_comm, sub_mul]

end UniqueCFT.Tube
end
