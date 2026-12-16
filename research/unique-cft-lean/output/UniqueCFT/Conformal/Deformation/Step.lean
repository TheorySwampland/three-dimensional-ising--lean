module

public import UniqueCFT.Conformal.ObservationBoundSignalExhaustion
public import UniqueCFT.Conformal.Deformation.Experiment

/-! A single step of an observation path, lifted to an orthogonal split
and then to a free spin box. The auxiliary box and the Hilbert space may
both depend on the microscopic index. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open Filter QFTModel.Ising3D Spin Deformation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (eventually_subset_box)

namespace Deformation

variable {E B F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {S : Finset Site} {a : ↥S → B} {b : ↥S → F}
  {T : Pattern S → E} {w : ↥S → E}

/-- Identifying a finite linear signal requires only the two coordinates
of each of its site vectors. -/
theorem splitSignal_of_linear (V : E →ₗᵢ[ℝ] WithLp 2 (B × F))
    (hT : T = Signal.linear w value)
    (hv : ∀ i, V (w i) = WithLp.toLp 2 (a i, b i)) :
    V ∘ T = splitSignal a b := by
  funext σ
  apply (WithLp.addEquiv 2 (B × F)).injective
  simp only [Function.comp_apply, hT, Signal.linear, map_sum, map_smul, hv, splitSignal,
    WithLp.coe_addEquiv, WithLp.ofLp_smul]
  apply Prod.ext <;> simp [Prod.fst_sum, Prod.snd_sum]

end Deformation

namespace Mixture.SignalPath

variable {ι : Type*} {l : Filter ι} {S : ι → Finset Site} {E B F : ι → Type}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, NormedAddCommGroup (B i)] [∀ i, InnerProductSpace ℝ (B i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  [∀ i, MeasurableSpace (B i)] [∀ i, BorelSpace (B i)] [∀ i, FiniteDimensional ℝ (B i)]
  [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)] [∀ i, FiniteDimensional ℝ (F i)]
  {ν : CriticalState} {Q : ι → ℕ → Prop} {D : ℝ} {m : ℕ}
  {U : ∀ i, Pattern (S i) → E i} {a u : ∀ i, ↥(S i) → B i}
  {b₀ b₁ g : ∀ i, ↥(S i) → F i}
  (X : SignalPath (fun i => Pattern (S i)) E)

/-- A cofinal sequence of free boxes supplies each step. -/
theorem step_of_cofinal_box (V : ∀ i, X.space i →ₗᵢ[ℝ] WithLp 2 (B i × F i))
    (h₀ : ∀ i, V i ∘ X.model m i = splitSignal (a i) (b₀ i))
    (h₁ : ∀ i, V i ∘ X.model (m + 1) i = splitSignal (a i) (b₁ i))
    (hi : ∀ i, V i ∘ X.embed i ∘ U i = splitSignal (u i) (g i))
    (hb : ∀ Q : ι → ℕ → Prop, (∀ i, ∀ᶠ r in atTop, Q i r) →
      ∃ R : ι → ℕ, (∀ i, Q i (R i)) ∧ (∀ i, S i ⊆ box (R i)) ∧
      let e := fun i => boxExperiment (box (R i)) (a i) (u i) (b₀ i) (b₁ i) (g i)
      LimL2Bound l (fun i => (e i).inputLaw)
        (fun i y => Real.log (density (e i).p (e i).T y) -
          Real.log (density (e i).p (e i).S y)) D) :
    X.Step l (fun i => mass ν (S i)) U m D := by
  refine X.step_of_cofinal_grid V fun Q hQ => ?_
  obtain ⟨R, hR, hS, hbound⟩ := hb Q hQ
  refine ⟨R, hR, hS, ?_⟩
  let e := fun i => boxExperiment (box (R i)) (a i) (u i) (b₀ i) (b₁ i) (g i)
  have hu (i) : (V i ∘ X.embed i ∘ U i) ∘ boxPattern (hS i) = (e i).U := by
    rw [hi, ← splitSignal_boxArray]
    rfl
  have hs (i) : (V i ∘ X.model m i) ∘ boxPattern (hS i) = (e i).S := by
    rw [h₀, ← splitSignal_boxArray]
    rfl
  have ht (i) : (V i ∘ X.model (m + 1) i) ∘ boxPattern (hS i) = (e i).T := by
    rw [h₁, ← splitSignal_boxArray]
    rfl
  simp only [hu, hs, ht]
  exact hbound

/-- A free experiment gives a patch change for the actual critical
marginal. Each mesh is allowed an arbitrary lower cutoff on the free
box radius before proving the uniform logarithmic bound. -/
theorem step_of_box (V : ∀ i, X.space i →ₗᵢ[ℝ] WithLp 2 (B i × F i))
    (h₀ : ∀ i, V i ∘ X.model m i = splitSignal (a i) (b₀ i))
    (h₁ : ∀ i, V i ∘ X.model (m + 1) i = splitSignal (a i) (b₁ i))
    (hi : ∀ i, V i ∘ X.embed i ∘ U i = splitSignal (u i) (g i))
    (hQ : ∀ i, ∀ᶠ r in atTop, Q i r)
    (hb : ∀ R : ι → ℕ, (∀ i, Q i (R i)) → (∀ i, S i ⊆ box (R i)) →
      let e := fun i => boxExperiment (box (R i)) (a i) (u i) (b₀ i) (b₁ i) (g i)
      LimL2Bound l (fun i => (e i).inputLaw)
        (fun i y => Real.log (density (e i).p (e i).T y) -
          Real.log (density (e i).p (e i).S y)) D) :
    X.Step l (fun i => mass ν (S i)) U m D := by
  refine X.step_of_cofinal_box V h₀ h₁ hi fun P hP => ?_
  choose R hR using fun i => ((hP i).and ((hQ i).and (eventually_subset_box (S i)))).exists
  have hS := fun i => (hR i).2.2
  exact ⟨R, fun i => (hR i).1, hS, hb R (fun i => (hR i).2.1) hS⟩

end Mixture.SignalPath
end UniqueCFT.Observation
end
