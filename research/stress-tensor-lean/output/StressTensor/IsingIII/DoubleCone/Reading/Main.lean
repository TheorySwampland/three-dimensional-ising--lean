module

public import StressTensor.IsingIII.DoubleCone.Reading.Distinct
import UniqueCFT.Conformal.WardTime
import StressTensor.Sampling

/-! The original separated magnetic and single-stress kernels inside a
joint extension. Coincident Euclidean times are allowed at distinct points. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.Reading

open Filter QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily JointField JointDistribution)
open QFTInfra.WickRotationReconstruction (wickRotate)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
  (ExtendsStress IsContinuation SeparatedKernel stressLabel orderedLabels stressComponent wickFactor)
open UniqueCFT
open StressTensor.IsingIII.OPE.Buffered
open scoped Topology ContDiff

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {mesh : ℕ → ℝ} {p : NormalizationTest}
    {h : IsMagneticCFTLimit ν z μ R Δ} {ha : IsVanishingMesh mesh}
    {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ} {k m n : ℕ}
    {Λ : Type*} {Y : JointField 2 (GNS.space R) Λ} {σ : Λ} {τ : JointField.TensorLabel 2 Λ}
    {V : JointDistribution 2 Λ} {K : SeparatedKernel Λ}
    (D : RealTime.Source h p ha) (M : RealTime.Unit.Model μ R p)
    (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (hY : ExtendsStress (D.joint M) Y σ τ V) (hK : IsContinuation V K) (hr : Tube.Reads V K)

#check @UniqueCFT.exists_time_separating_curve
#check @separated_iff

include hT hK in
private theorem extend_time (l : Fin n → Λ) (c : ℂ)
    (q : Config 2 n → Config 2 k × Config 2 m) (hq : Continuous q)
    (hs : ∀ X, Function.Injective X → IsSeparated (q X).1 (q X).2) (A : Fin k → Tensor)
    (he : ∀ X, (Function.Injective fun a => X a 0) →
      c * K n l X = (T.kernel k m (q X).1 (q X).2 A : ℂ))
    (X : Config 2 n) (hx : Function.Injective X) :
    c * K n l X = (T.kernel k m (q X).1 (q X).2 A : ℂ) := by
  obtain ⟨Y,hy,ht⟩ := UniqueCFT.exists_time_separating_curve X
  have hq' : Tendsto (q ∘ Y) (𝓝[>] (0 : ℝ)) (𝓝[{p | IsSeparated p.1 p.2}] (q X)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(hq.tendsto _).comp hy, ht.mono fun t h => hs _ (injective_of_time h)⟩
  have hf := ((hT.smooth k m A).continuousOn (q X) (hs X hx)).tendsto.comp hq'
  have hg := ((hK.analytic n l X hx).continuousAt.tendsto.comp hy).const_mul c
  refine tendsto_nhds_unique_of_eventuallyEq hg
    ((Complex.continuous_ofReal.tendsto _).comp hf) ?_
  exact ht.mono fun t h => he (Y t) h

include hℓ hT hY hK hr

/-- The magnetic normalization is independent of the extension. -/
theorem magnetic (x : Config 2 n) (hx : Function.Injective x) :
    K n (fun _ => σ) x = (T.kernel 0 n ![] x ![] : ℂ) := by
  rw [← one_mul (K n _ x)]
  refine extend_time hT hK _ _ (fun X : Config 2 n => ((![] : Config 2 0), X))
    (continuous_const.prodMk continuous_id) (fun _ hi => ?_) ![] ?_ x hx
  · exact separated_iff.mpr ⟨Function.injective_of_subsingleton _,hi,fun j => j.elim0⟩
  intro X ht
  rw [one_mul]
  exact magnetic_distinct D M hℓ hT hY hK hr X ht

/-- The inserted pair of lower indices alone loses its Wick factor.
No symmetrization of the matrix unit is necessary. -/
theorem stress (x : Config 2 n) (hx : Function.Injective x) (u : Point 2)
    (hu : u ∉ Set.range x) (i j : Fin 3) :
    stressComponent K τ (fun _ => σ) x u i j =
      (T.kernel 1 n ![u] x ![Matrix.single i j 1] : ℂ) := by
  let q : Config 2 (n+1) → Config 2 1 × Config 2 n := fun X => (![X 0], Fin.tail X)
  have hq : Continuous q := by
    refine Continuous.prodMk (continuous_pi fun a => ?_) (continuous_pi fun b => ?_)
    · fin_cases a
      exact continuous_apply 0
    · exact continuous_apply b.succ
  have hs (X : Config 2 (n+1)) (hi : Function.Injective X) : IsSeparated (q X).1 (q X).2 := by
    refine separated_iff.mpr ⟨Function.injective_of_subsingleton _,
      hi.comp (Fin.succ_injective n), ?_⟩
    intro k b
    fin_cases k
    exact fun he => (Fin.succ_ne_zero b) (hi he.symm)
  have he (X : Config 2 (n+1)) (ht : Function.Injective fun a => X a 0) :
      (wickFactor i j)⁻¹ * K (n+1) (Fin.cons (τ i j) (fun _ => σ)) X =
        (T.kernel 1 n (q X).1 (q X).2 ![Matrix.single i j 1] : ℂ) := by
    have ht' : Function.Injective (fun a =>
        (Fin.cons (X 0) (Fin.tail X) : Config 2 (n+1)) a 0) := by
      rw [Fin.cons_self_tail]
      exact ht
    have hv := stress_distinct D M hℓ hT hY hK hr (Fin.tail X) (X 0) ht' i j
    rw [stressComponent, Fin.cons_self_tail] at hv
    exact hv
  have ha := extend_time hT hK (Fin.cons (τ i j) (fun _ => σ)) (wickFactor i j)⁻¹ q hq hs
    ![Matrix.single i j 1] he (Fin.cons u x) (Fin.cons_injective_iff.mpr ⟨hu,hx⟩)
  simpa only [q, Fin.cons_zero, Fin.tail_cons, stressComponent] using ha

#check @magnetic
#print axioms magnetic
#check @stress
#print axioms stress

end StressTensor.IsingIII.DoubleCone.Reading
end
