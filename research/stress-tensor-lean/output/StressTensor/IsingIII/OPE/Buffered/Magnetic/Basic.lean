module

public import StressTensor.IsingIII.OPE.Buffered.Cut
public import StressTensor.Joint.Probe.Basic
import StressTensor.Shear.Fusion.Probe
import Mathlib.Tactic.Linarith

/-! Ordered point vectors in the original magnetic unit. Their
defining approximants are compact positive-time Euclidean words. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Magnetic

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped Topology InnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {n m : ℕ}
    {X : Config 2 n} {Y : Config 2 m}

def Ordered (X : Config 2 n) : Prop :=
  (∀ i, 0 < X i 0) ∧ StrictMono (fun i => X i 0)

theorem Ordered.injective (hX : Ordered X) : Function.Injective X :=
  fun _ _ he => hX.2.injective (congrFun he 0)

def Narrows (X : Config 2 n) (u : ℕ → OrderedTest n) : Prop :=
  ∀ i, Joint.Pinches (X i) (fun k => (u k).f i)

theorem Ordered.exists_narrowing (hX : Ordered X) :
    ∃ u : ℕ → OrderedTest n, Narrows X u := by
  choose f hf using fun i => Shear.Fusion.exists_pinches (X i)
  have hsmall (i : Fin n) (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ k in atTop, ∀ x ∈ tsupport ⇑(f i k), |x 0 - X i 0| ≤ δ := by
    filter_upwards [hf i δ hδ] with k hk x hx
    have hv := Metric.mem_closedBall.mp (closure_minimal hk.support Metric.isClosed_closedBall hx)
    simpa only [Real.dist_eq] using (dist_le_pi_dist x (X i) 0).trans hv
  have hc : ∀ᶠ k in atTop, ∀ i, HasCompactSupport ⇑(f i k) :=
    eventually_all.mpr fun i => (hf i 1 one_pos).mono fun _ hk => hk.hasCompactSupport
  have hp : ∀ᶠ k in atTop, ∀ i, ∀ x ∈ tsupport ⇑(f i k), 0 < x 0 := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [hsmall i _ (half_pos (hX.1 i))] with k hk x hx
    linarith only [hX.1 i,(abs_le.mp (hk x hx)).1]
  have ho : ∀ᶠ k in atTop, ∀ i j, i < j → ∀ x ∈ tsupport ⇑(f i k),
      ∀ y ∈ tsupport ⇑(f j k), x 0 < y 0 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i < j
    · have hgap : X i 0 < X j 0 := hX.2 hij
      have hd : 0 < (X j 0 - X i 0) / 3 := by linarith only [hgap]
      filter_upwards [hsmall i _ hd,hsmall j _ hd] with k h₁ h₂ _ x hx y hy
      linarith only [hgap,(abs_le.mp (h₁ x hx)).2,(abs_le.mp (h₂ y hy)).1]
    exact Eventually.of_forall fun _ h' => (hij h').elim
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hc.and (hp.and ho))
  let hn (k : ℕ) := hN (k+N) (Nat.le_add_left _ _)
  refine ⟨fun k => ⟨fun i => f i (k+N),(hn k).1,(hn k).2.1,(hn k).2.2⟩, ?_⟩
  intro i δ hδ
  exact (tendsto_add_atTop_nat N).eventually (hf i δ hδ)

open scoped Classical in
/-- The value away from the ordered region is unused. On the ordered
region every narrowing sequence will be proved to give this limit. -/
def vector (h : IsMagneticCFTLimit ν z μ R Δ) (X : Config 2 n) : GNS.space R :=
  if hX : Ordered X then limUnder atTop (fun k =>
    (Wick.actualPair h.2.1.reconstruction).word (hX.exists_narrowing.choose k)) else 0

end StressTensor.IsingIII.OPE.Buffered.Magnetic
end
