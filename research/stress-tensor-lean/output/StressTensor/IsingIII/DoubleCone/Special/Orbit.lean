module

public import StressTensor.IsingIII.DoubleCone.Special.Generator
public import StressTensor.IsingIII.DoubleCone.Special.Cutoff
public import StressTensor.IsingIII.WardCharge.Observable.Flow.Motion.Main
public import StressTensor.IsingIII.WardCharge.Observable.Flow.Test.Quotient
public import StressTensor.IsingIII.WardCharge.Observable.Flow.Support.Main
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! A strong solution in the generator graph agrees with the unitary
orbit. Apply this to magnetic words along the compactly supported velocity. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.Special

open Filter Set QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
open UniqueCFT UniqueCFT.GNS.Spectrum
open FieldIdentity (LocalWord)
open scoped Topology ContDiff InnerProductSpace SchwartzMap

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {n m : ℕ} {a r : ℝ} {i : Fin 3}
    {O P : Set (Point 2)} {x y : Point 2} {f : RealTest}
    {F : Fin n → RealTest} {G : Fin m → RealTest}

open Deformation.Variation (Motion)
variable {v : Fin 3 → RealTest} {s t δ : ℝ}

open WardCharge.Observable.Local (generatorGraph mem_generatorGraph generatorGraph_iff_pairing
  orbit_derivative_at LocalOrbits)
open WardCharge.Observable.Flow (motion_add act_quotient act_support_preimage)
variable (hσ : IsMagneticCFTLimit ν z μ R Δ)

section Uniqueness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- No continuity of the graph derivative is needed. Differentiate
the squared distance to the true orbit. -/
theorem orbit_unique (U : OneParameterUnitaryGroup E) (p : ℝ → E)
    (hp : ∀ s : ℝ, |s| < δ → ∃ w, HasDerivAt p w s ∧ (p s,w) ∈ generatorGraph U)
    (ht : |t| < δ) : U.U t (p 0) = p t := by
  have hδ := (abs_nonneg t).trans_lt ht
  obtain ⟨q,_,hq⟩ := hp 0 (by rwa [abs_zero])
  let F (s : ℝ) := p s - U.U s (p 0)
  let d (s : ℝ) := ⟪F s,F s⟫_ℂ
  have hd (s : ℝ) (hs : s ∈ Set.Ioo (-δ) δ) : HasDerivAt d 0 s := by
    obtain ⟨w,hw,hg⟩ := hp s (abs_lt.mpr hs)
    have hu := orbit_derivative_at U hq s
    have h₁ : (U.U s (p 0),U.U s q) ∈ generatorGraph U := by
      rw [mem_generatorGraph]
      have hu' : HasDerivAt (fun t => U.U t (p 0)) (U.U s q) (s + 0) := by
        rwa [add_zero]
      have he := hu'.comp_const_add s 0
      refine he.congr_of_eventuallyEq (Eventually.of_forall fun a => ?_)
      dsimp only
      rw [add_comm s a, U.add, ContinuousLinearMap.comp_apply]
    have h₂ : (F s,w - U.U s q) ∈ generatorGraph U := (generatorGraph U).sub_mem hg h₁
    have h₃ := (generatorGraph_iff_pairing U _ _).mp h₂ _ _ h₂
    have hf : HasDerivAt F (w - U.U s q) s := hw.fun_sub hu
    exact (hf.inner ℂ hf).congr_deriv (by rw [h₃, neg_add_cancel])
  have he : d t = d 0 := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun _ hs => (hd _ hs).deriv) (abs_lt.mp ht) ⟨neg_lt_zero.mpr hδ,hδ⟩
  have hz : d 0 = 0 := by simp [d,F,U.zero]
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp (he.trans hz) : F t = 0)).symm

end Uniqueness

variable (B : Motion v) (hv : IsCompactFamily v)

include hv in
theorem test_limit (Δ : ℝ) (hs : |s| < B.r) (hf : HasCompactSupport ⇑f) :
    Tendsto (fun t : ℝ => (t-s)⁻¹ • (B.act Δ t f hf - B.act Δ s f hf)) (𝓝[≠] s)
      (𝓝 (wardTest Δ v (B.act Δ s f hf))) := by
  have ht : Tendsto (fun t : ℝ => t-s) (𝓝[≠] s) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · exact ((continuous_id.sub continuous_const).tendsto' s 0 (sub_self s)).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (h : t ≠ s)
      exact sub_ne_zero.mpr h
  have hh := (act_quotient B hv Δ hs f hf).comp ht
  simpa only [Function.comp_def, add_sub_cancel] using hh

#check @orbit_unique
#print axioms orbit_unique
#check @test_limit
#print axioms test_limit

end StressTensor.IsingIII.DoubleCone.Special
end
