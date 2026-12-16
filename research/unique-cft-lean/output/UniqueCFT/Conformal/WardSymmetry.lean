module

public import QFTModel.Ising3D.QuantumFieldTheory.Definition.SeparatedKernel

/-! Permutation symmetry of the separated kernels follows from the symmetry
of the products defining the moments of a random field. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open MeasureTheory QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped ContDiff

variable {μ : FieldLaw} {K : CorrelationKernel} {n : ℕ}

/-- Relabel all insertions simultaneously in the kernel and the test. -/
private theorem represents_relabelled (hK : RepresentsSeparatedMoments μ K)
    (σ : (m : ℕ) → Equiv.Perm (Fin m)) :
    RepresentsSeparatedMoments μ (fun m x => K m (x ∘ σ m)) := by
  obtain ⟨M, hm, hk⟩ := hK
  let e (m : ℕ) : Config 2 m ≃L[ℝ] Config 2 m :=
    ContinuousLinearEquiv.piCongrLeft ℝ (fun _ => Point 2) (σ m)
  have he (m) (x : Config 2 m) (i : Fin m) : e m x (σ m i) = x i :=
    congrFun ((e m).symm_apply_apply x) i
  let A (m : ℕ) : Test 2 m →L[ℂ] Test 2 m :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (e m)
  refine ⟨fun m => (M m).comp (A m), ?_, fun m => ⟨?_, ?_⟩⟩
  · intro m f
    obtain ⟨hi, t, ht, _⟩ := hm m f
    obtain ⟨_, g, hg, hmg⟩ := hm m (f ∘ σ m)
    refine ⟨hi, t, ht, ?_⟩
    have hat : A m t = g := by
      ext x
      change t (e m x) = g x
      rw [ht, hg, ← Equiv.prod_comp (σ m) (fun i => f i (e m x i))]
      simp only [he, Function.comp_apply]
    change M m (A m t) = _
    rw [hat, hmg]
    congr 1
    unfold mixedMoment
    exact congrArg (fun F : TemperedField → ℝ => ∫ z, F z ∂μ.toMeasure)
      (funext fun z => Equiv.prod_comp (σ m) (fun i => z (f i)))
  · exact (hk m).1.comp (e m).symm.contDiff.contDiffOn
      (fun _ hx => Function.Injective.comp hx (σ m).injective)
  · intro f hf hd
    let B := (e m).toHomeomorph
    have hA : (A m f : Config 2 m → ℂ) = f ∘ B := rfl
    have hfc : HasCompactSupport (A m f : Config 2 m → ℂ) :=
      hf.comp_homeomorph B
    have hfd : Disjoint (tsupport (A m f : Config 2 m → ℂ)) (coincidenceLocus 2 m) := by
      rw [hA, tsupport_comp_eq_preimage, Set.disjoint_left]
      rintro x hx ⟨i, j, hij, heq⟩
      apply Set.disjoint_left.mp hd hx
      exact ⟨σ m i, σ m j, (σ m).injective.ne hij,
        (he m x i).trans (heq.trans (he m x j).symm)⟩
    obtain ⟨hi, hm'⟩ := (hk m).2 (A m f) hfc hfd
    let C := B.toMeasurableEquiv
    have hB : MeasurePreserving C volume volume :=
      volume_measurePreserving_piCongrLeft (fun _ => Point 2) (σ m)
    let G (x : Config 2 m) : ℂ := K m x * A m f x
    have hG (x : Config 2 m) : (K m (x ∘ σ m) : ℂ) * f x = G (C.symm x) := by
      change _ = (K m (x ∘ σ m) : ℂ) * f (C (C.symm x))
      rw [C.apply_symm_apply]
    change Integrable (fun x => (K m (x ∘ σ m) : ℂ) * f x) volume ∧
      M m (A m f) = ∫ x, (K m (x ∘ σ m) : ℂ) * f x
    simp_rw [hG]
    exact ⟨hB.symm.integrable_comp_of_integrable hi, hm'.trans (hB.symm.integral_comp' G).symm⟩

/-- Symmetry under relabelling holds pointwise at every separated configuration. -/
theorem kernel_relabel (hK : RepresentsSeparatedMoments μ K)
    {x : Config 2 n} (hx : Function.Injective x) (σ : Equiv.Perm (Fin n)) :
    K n (x ∘ σ) = K n x := by
  let p (m : ℕ) : Equiv.Perm (Fin m) := if h : n = m then h ▸ σ else 1
  have hp : p n = σ := by simp [p]
  have h := hK.eq_on_distinct (represents_relabelled hK p) hx
  change K n (x ∘ p n) = _ at h
  rwa [hp] at h

end UniqueCFT
end
