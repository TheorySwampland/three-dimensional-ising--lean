module

public import StressTensor.Conservation.Basic
public import StressTensor.Sampling
import NonzeroQFT.AngularDensityUniqueness

/-! Reindexing mixed moments and moving a differentiated insertion to the
first slot. Values at coincident configurations need never be compared. -/

@[expose] public section
noncomputable section
namespace StressTensor.Conservation

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (isOpen_setOf_injective_config)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ} {K : MixedKernel}
    {k m n l : ℕ} {x : Config 2 k} {y : Config 2 m}

/-- Permutations act independently on the two species. -/
theorem separated_reindex (hs : IsSeparated x y) (e : Fin n ≃ Fin k) (g : Fin l ≃ Fin m) :
    IsSeparated (x ∘ e) (y ∘ g) := by
  obtain ⟨hx, hy, hxy⟩ := separated_iff.mp hs
  exact separated_iff.mpr
    ⟨hx.comp e.injective, hy.comp g.injective, fun i j => hxy (e i) (g j)⟩

/-- Exact at any mesh, including repeated sites. -/
theorem lattice_reindex (ν : CriticalState) (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ)
    (a : ℝ) (p : Fin k → Site) (q : Fin m → Site) (A : Fin k → Tensor)
    (e : Fin n ≃ Fin k) (g : Fin l ≃ Fin m) :
    latticeMoment ν z ℓ a (p ∘ e) (q ∘ g) (A ∘ e) = latticeMoment ν z ℓ a p q A := by
  unfold latticeMoment
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  exact congrArg₂ (· * ·)
    (e.prod_comp (fun i => contract (A i) (latticeTensor ℓ σ (p i)) / a ^ 3))
    (g.prod_comp (fun i => (z a : ℝ) * spinValue σ (q i)))

/-- The mixed kernel inherits simultaneous relabeling of the actual
positions and polarizations. No covariance axiom is required. -/
theorem kernel_reindex (hl : HasSeparatedLimit ν z ℓ K) (hs : IsSeparated x y)
    (A : Fin k → Tensor) (e : Fin n ≃ Fin k) (g : Fin l ≃ Fin m) :
    K n l (x ∘ e) (y ∘ g) (A ∘ e) = K k m x y A := by
  have h₁ := hl n l _ _ (separated_reindex hs e g) (A ∘ e)
    (sample (x ∘ e)) (sample (y ∘ g)) (fun _ ha => ⟨nearest _ ha, nearest _ ha⟩)
  have h₂ := hl k m _ _ hs A (sample x) (sample y)
    (fun _ ha => ⟨nearest _ ha, nearest _ ha⟩)
  exact tendsto_nhds_unique
    (h₁.congr fun a => lattice_reindex ν z ℓ a (sample x a) (sample y a) A e g) h₂

/-- A sufficiently small displacement of one stress preserves separation. -/
theorem separated_update (hs : IsSeparated x y) (i : Fin k) :
    ∀ᶠ u in 𝓝 (x i), IsSeparated (Function.update x i u) y := by
  have hc : Continuous (fun u : Point 2 => Fin.append (Function.update x i u) y) :=
    (Fin.continuous_append k m).comp
      ((continuous_const.update i continuous_id).prodMk continuous_const)
  have ht : Tendsto (fun u : Point 2 => Fin.append (Function.update x i u) y)
      (𝓝 (x i)) (𝓝 (Fin.append x y)) := by
    simpa using hc.tendsto (x i)
  exact ht ((isOpen_setOf_injective_config 2 (k + m)).mem_nhds hs)

private theorem update_reindex {E : Type} (f : Fin (k + 1) → E)
    (e : Equiv.Perm (Fin (k + 1))) {i : Fin (k + 1)} (he : e 0 = i) (u : E) :
    Function.update f i u ∘ e = Fin.cons u (fun j : Fin k => f (e j.succ)) := by
  rw [← he, Function.update_comp_eq_of_injective _ e.injective]
  funext j
  cases j using Fin.cases <;> simp

/-- It suffices to prove the conservation law with the differentiated
insertion in front. The passage to derivatives uses equality of germs. -/
theorem conserved_of_head (hl : HasSeparatedLimit ν z ℓ K) (h : IsHeadConserved K) :
    IsConserved K := by
  intro k m x y hs A i b
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    let e : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 i
    have he : e 0 = i := Equiv.swap_apply_left 0 i
    let p : Config 2 k := fun j => x (e j.succ)
    let B : Fin k → Tensor := fun j => A (e j.succ)
    have hfront : IsSeparated (Fin.cons (x i) p) y := by
      rw [show Fin.cons (x i) p = x ∘ e by
        simpa only [Function.update_eq_self] using (update_reindex x e he (x i)).symm]
      exact separated_reindex hs e (Equiv.refl _)
    refine Eq.trans (Finset.sum_congr rfl ?_) (h k m (x i) p y hfront B b)
    intro d _
    have heq : (fun u : Point 2 => K (k + 1) m (Function.update x i u) y
        (Function.update A i (Matrix.single d b 1))) =ᶠ[𝓝 (x i)]
        (fun u => K (k + 1) m (Fin.cons u p) y (Fin.cons (Matrix.single d b 1) B)) := by
      filter_upwards [separated_update hs i] with u hu
      have hperm := kernel_reindex hl hu (Function.update A i (Matrix.single d b 1))
        e (Equiv.refl _)
      rw [update_reindex x e he, update_reindex A e he] at hperm
      exact hperm.symm
    rw [heq.fderiv_eq]

end StressTensor.Conservation
end
