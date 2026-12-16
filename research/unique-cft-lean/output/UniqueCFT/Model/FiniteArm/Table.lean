module

public import UniqueCFT.Model.FiniteArm.Lift
public import UniqueCFT.Lattice.FiniteArm.Measurable
public import UniqueCFT.Selection.FiniteArm.Multiplier

/-!
# From spatial pulse tables to the magnetic comparison family

The Hilbert space and the net may vary with the limiting field. The
geometric constants do not. The budget is the actual integrated series
of finite arm costs, not an additional hypothesis on the net.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real TopologicalSpace
open UniqueCFT.Entropy UniqueCFT.Entropy.FiniteArm Sweep PulseWord.Algebra
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory ContactTransfer

universe u

/-- Input at a single realization. The local budget in the short and
long comparisons is fixed by the same net as the spatial trials. -/
def SpatialTables (P : Costs) (A a b : ℝ) (N : ℕ) (t : ℕ → ℝ) (i : ℝ → ℝ) : Prop :=
  ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (_ : SeparableSpace H)
    (Ω : H) (M : Set ℂ → VonNeumannAlgebra H),
    Vacuum Ω ∧ PlanarLocal M ∧ PlanarRigid Ω M ∧ (∀ᵐ s, CircleCover M (exp s)) ∧
    (∀ᵐ s, NetTrials Ω M (exp s) (fun j => exp (t j)) (fun _ => exp s)) ∧
    ∀ n ≥ N, ∃ ε, Guard (dyadic n) ε ∧
      TableStep Ω P (netContact Ω M) i (localCost (netArm Ω M) a b) A (dyadic n) ε

/-- Common positive steps and normalization interval for all bounded
realizations. Only the fixed-step geometric inputs remain. -/
def UniformTables (ν : CriticalState) (φ : NormalizationTest) (α p : ℝ)
    (I : FieldLaw → ℝ → ℝ) : Prop :=
  ∀ D : ℝ, 0 < D → ∃ (P : Costs) (A a b : ℝ) (N : ℕ),
    4 ≤ A ∧ 0 < a ∧ a < b ∧
    ∀ (t : ℕ → ℝ) (μ : FieldLaw), Tendsto t atTop atTop →
      IsSubsequentialScalingLimit ν φ (fun j => exp (-(t j))) μ →
      (∀ j, baseReading ν α p (t j) ≤ D) → SpatialTables.{u} P A a b N t (I μ)

variable {ν : CriticalState} {φ : NormalizationTest} {I : FieldLaw → ℝ → ℝ}
  {α p γ B D A a b : ℝ} {P : Costs} {N : ℕ} {t : ℕ → ℝ} {i : ℝ → ℝ}

theorem SpatialTables.tangent (h : SpatialTables.{u} P A a b N t i)
    (hA : 4 ≤ A) (ha : 0 < a) (hab : a ≤ b)
    (hp : PolygonMean ν α p γ B) (hα : 0 < α) (hγ : 2*α < 1-γ)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (ht : Tendsto t atTop atTop)
    (hd : ∀ j, baseReading ν α p (t j) ≤ D) :
    ∃ F, Tangent ν P α A (localBound α γ (B*(1+D)) a b) N t F i (localCost F a b) := by
  obtain ⟨H,add,inner,complete,separable,Ω,M,hv,hM,hr,hc,htest,hw⟩ := h
  have hn := hc.mono fun _ hs => hM.straight hv.unit hr hs
  have hl := hp.law hα hB hv.unit ht hd hn htest
  obtain ⟨F,he,hnn,hm⟩ := netArm.representative hv.unit hM hc hl
  have hg := hp.growth_of_same hα hB hD hv.unit ht hd hl htest he hnn hm
  have hG := (hg.local_budget hγ ha hab).2
  rw [← he.localCost ha hab] at hG
  exact ⟨netArm Ω M,Tangent.of_net ν hv ht hl htest hA (he.symm.arms hg.arms) hG hw⟩

theorem UniformTables.tangents (h : UniformTables.{u} ν φ α p I)
    (hp : PolygonMean ν α p γ B) (hα : 0 < α) (hγ : 2*α < 1-γ) (hB : 0 ≤ B) :
    UniformTangents ν φ α p I := by
  intro D hD
  obtain ⟨P,A,a,b,N,hA,ha,hab,hs⟩ := h D hD
  refine ⟨P,A,localBound α γ (B*(1+D)) a b,N,hA,
    localBound_nonneg hγ (by positivity) ha hab.le,?_⟩
  intro t μ ht hμ hd
  obtain ⟨F,hf⟩ := (hs t μ ht hμ hd).tangent hA ha hab.le hp hα hγ hB hD.le ht hd
  exact ⟨F,_,hf⟩

end UniqueCFT.Selection.FiniteArm
end
