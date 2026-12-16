module

public import QFTModel.Ising3D.QuantumFieldTheory.Definition.SeparatedKernel
import NonzeroQFT.AngularVolume

/-! A rigid motion of all insertions preserves Lebesgue measure, the
separated locus and the kernel of a Euclidean moment distribution. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom MeasureTheory
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (rotationConfigEquiv rotationPointEquiv measurePreserving_rotationConfigEquiv rotationTestCLM)
open scoped ContDiff

variable {μ : FieldLaw} {K : CorrelationKernel} {n : ℕ}

private def motion (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1)
    (v : Point 2) : Config 2 n ≃ₜ Config 2 n :=
  (rotationConfigEquiv Q hQ).toHomeomorph.trans (Homeomorph.addRight fun _ => v)

private theorem measurePreserving_motion (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Q.transpose * Q = 1) (v : Point 2) :
    MeasurePreserving (motion (n := n) Q hQ v).toMeasurableEquiv volume volume :=
  (measurePreserving_add_right volume (fun _ : Fin n => v)).comp
    (measurePreserving_rotationConfigEquiv Q hQ)

private theorem injective_motion (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Q.transpose * Q = 1) (v : Point 2) {x : Config 2 n} :
    Function.Injective (motion Q hQ v x) ↔ Function.Injective x := by
  constructor
  · intro h i j hij
    exact h (congrArg (fun y : Point 2 => Q.mulVec y + v) hij)
  · intro h i j hij
    change Q.mulVec (x i) + v = Q.mulVec (x j) + v at hij
    exact h ((rotationPointEquiv Q hQ).injective (add_right_cancel hij))

private theorem represents_moved_kernel (hK : RepresentsSeparatedMoments μ K)
    (he : ∀ M : MomentDistribution, RepresentsFieldMoments μ M → IsEuclideanInvariant M)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1) (v : Point 2) :
    RepresentsSeparatedMoments μ (fun n x => K n ((motion Q hQ v).symm x)) := by
  obtain ⟨M, hm, hk⟩ := hK
  refine ⟨M, hm, fun n => ⟨?_, ?_⟩⟩
  · have hs : ContDiff ℝ ∞ (motion (n := n) Q hQ v).symm :=
      (rotationConfigEquiv Q hQ).symm.contDiff.comp
        (contDiff_id.add (contDiff_const (c := fun _ : Fin n => -v)))
    apply (hk n).1.comp hs.contDiffOn
    intro x hx
    exact (injective_motion Q hQ v).mp (by rwa [Homeomorph.apply_symm_apply])
  intro f hf hd
  let A := motion (n := n) Q hQ v
  let g : Test 2 n := rotationTestCLM Q hQ (f.compSubConstCLM ℝ (fun _ => -v))
  have hg (x) : g x = f (A x) := by
    change f ((rotationConfigEquiv Q hQ x) - fun _ => -v) = _
    simp only [sub_eq_add_neg, Pi.neg_def, neg_neg]
    rfl
  have heq : (g : Config 2 n → ℂ) = f ∘ A := funext hg
  have hgc : HasCompactSupport (g : Config 2 n → ℂ) := heq.symm ▸ hf.comp_homeomorph A
  have hgd : Disjoint (tsupport (g : Config 2 n → ℂ)) (coincidenceLocus 2 n) := by
    rw [heq, tsupport_comp_eq_preimage, Set.disjoint_left]
    rintro x ht ⟨i, j, hij, heq⟩
    exact Set.disjoint_left.mp hd ht ⟨i, j, hij, congrArg (fun y : Point 2 => Q.mulVec y + v) heq⟩
  obtain ⟨hi, hM⟩ := (hk n).2 g hgc hgd
  have hA : MeasurePreserving A.toMeasurableEquiv volume volume :=
    measurePreserving_motion Q hQ v
  let G : Config 2 n → ℂ := fun y => (K n y : ℂ) * g y
  have hGa (x : Config 2 n) :
      (K n (A.symm x) : ℂ) * f x = G (A.toMeasurableEquiv.symm x) := by
    change _ = (K n (A.symm x) : ℂ) * g (A.symm x)
    rw [hg, A.apply_symm_apply]
  change Integrable (fun x => (K n (A.symm x) : ℂ) * f x) volume ∧
    M n f = ∫ x, (K n (A.symm x) : ℂ) * f x
  simp_rw [hGa]
  refine ⟨hA.symm.integrable_comp_of_integrable hi, ?_⟩
  rw [hA.symm.integral_comp' G, ← he M hm n Q v hQ f g hg]
  exact hM

/-- Euclidean invariant moment distributions give pointwise invariant
separated kernels, also for orientation reversing transformations. -/
theorem kernel_motion (hK : RepresentsSeparatedMoments μ K)
    (he : ∀ M : MomentDistribution, RepresentsFieldMoments μ M → IsEuclideanInvariant M)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1) (v : Point 2)
    {x : Config 2 n} (hx : Function.Injective x) :
    K n (fun i => Q.mulVec (x i) + v) = K n x := by
  have h := hK.eq_on_distinct (represents_moved_kernel hK he Q hQ v)
    ((injective_motion Q hQ v).mpr hx)
  change K n (motion Q hQ v x) = _
  simpa only [Homeomorph.symm_apply_apply] using h.symm

end UniqueCFT
end
