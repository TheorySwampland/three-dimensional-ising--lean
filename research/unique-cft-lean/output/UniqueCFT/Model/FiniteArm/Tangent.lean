module

public import UniqueCFT.Selection.FiniteArm.Aperture
public import UniqueCFT.Lattice.FiniteArm.Secant
public import UniqueCFT.Selection.FiniteArm.Realization
public import UniqueCFT.Model.Saturation

/-!
# Finite-arm comparison along magnetic tangents

The magnetic orbit supplies its own compactness. The strip contribution
is identified by positive-distance rectangle tests, and the straight
contacts by interior probes on the same sequence of lattices.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real Loop
open UniqueCFT.Entropy UniqueCFT.Entropy.FiniteArm Sweep PulseWord.Algebra
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory ContactTransfer
open scoped Topology

/-- Fixed-step geometry and lower transfer on one convergent orbit.
No derivative of the limiting contact at zero is assumed. -/
structure Tangent (ν : CriticalState) (P : Costs) (α A B : ℝ) (N : ℕ)
    (t : ℕ → ℝ) (F : ℝ → ℝ → ℝ) (i G : ℝ → ℝ) : Prop where
  arms : Arms α F
  budget : Budget α B G
  steps : ∀ n ≥ N, ∃ ε, Guard (dyadic n) ε ∧ Step P F i G A (dyadic n) ε
  lower : ∀ v ∈ Ioo (0 : ℝ) 1, ∀ z < armMean α F v,
    ∀ᶠ j in atTop, z ≤ armReading ν α v (t j)

variable {ν : CriticalState} {p : NormalizationTest} {α A B D η : ℝ} {P : Costs}
  {N : ℕ} {t : ℕ → ℝ} {F : ℝ → ℝ → ℝ} {i G : ℝ → ℝ}

theorem Tangent.of_net {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}
    (ν : CriticalState) (hv : Vacuum Ω) (ht : Tendsto t atTop atTop)
    (hd : ∀ᵐ s, Law (netContact Ω M (exp s)))
    (htest : ∀ᵐ s, NetTrials Ω M (exp s) (fun j => exp (t j)) (fun _ => exp s))
    (hA : 4 ≤ A) (hF : Arms α (netArm Ω M)) (hG : Budget α B G)
    (hs : ∀ n ≥ N, ∃ ε, Guard (dyadic n) ε ∧
      TableStep Ω P (netContact Ω M) i G A (dyadic n) ε) :
    Tangent ν P α A B N t (netArm Ω M) i G := by
  refine ⟨hF,hG,?_,fun _ h _ hz => netArm.transfer ν hv.unit ht hd htest hG.positive hF h.1 hz⟩
  intro n hn
  obtain ⟨ε,he,hw⟩ := hs n hn
  exact ⟨ε,he,hw.step hv hd (dyadic_pos n) hA⟩

variable {S : ℝ → ℝ → ℝ} {I : FieldLaw → ℝ → ℝ}

/-- The transfer for the actual magnetic law. The common bound on the
strip reading comes from the lattice, independently of the aperture. -/
theorem transfers_of_magnetic (hi : HasStripReading ν p I) (hα : 0 < α)
    (h : ∀ ε ∈ Ioc 0 η, ∀ (u : ℕ → ℝ) (μ : FieldLaw), Tendsto u atTop atTop →
      IsSubsequentialScalingLimit ν p (fun j => exp (-(u j))) μ →
      (∀ j, S ε (u j) - pairReading ν α (u j) ≤ 1) →
      ∃ F G, Tangent ν P α A B N u F (I μ) G) :
    ∃ D : ℝ, Transfers P α A B D N η S (pairReading ν α) (armReading ν α) := by
  obtain ⟨D,hD⟩ := plane_smoothed_pair_bound ν hα
  refine ⟨D,?_⟩
  intro ε hε t ht he
  obtain ⟨k,z,hk,hz⟩ := magneticOrbit_compactTail ν p t ht
  have hu := ht.comp hk.tendsto_atTop
  obtain ⟨μ,hμ,rfl⟩ := exists_law_of_magneticOrbit_tendsto hu hz
  obtain ⟨F,G,hf⟩ := h ε hε (t ∘ k) μ hu hμ (fun j => he (k j))
  have hx := hi.average hα hu hz
  have hm : MeanBound α (fun s => exp s * I μ (2*exp s)) D :=
    ⟨hi.density_integrable ⟨_,hμ⟩ hα,
      le_of_tendsto hx (Eventually.of_forall fun j => (hD (t (k j))).2)⟩
  exact ⟨k,F,I μ,G,hk,⟨hf.arms,hm,hf.budget,hf.steps⟩,hx,hf.lower⟩

/-- The exact lattice deficit, uniformly on compact intervals of
physical apertures and after arbitrary bounded shifts in time. -/
theorem magnetic_lower {K δ : ℝ} (hi : HasStripReading ν p I) (hα : 0 < α)
    (h : ∀ ε ∈ Ioc 0 η, ∀ (u : ℕ → ℝ) (μ : FieldLaw), Tendsto u atTop atTop →
      IsSubsequentialScalingLimit ν p (fun j => exp (-(u j))) μ →
      (∀ j, S ε (u j) - pairReading ν α (u j) ≤ 1) →
      ∃ F G, Tangent ν P α A B N u F (I μ) G)
    (hα' : α < 1/4) (hA : 4 ≤ A) (hB : 0 ≤ B)
    (hη : 0 < η) (hη' : η < 1) (hδ : 0 < δ) (hK : 0 ≤ K)
    (hm : ∀ t, AntitoneOn (fun ε => S ε t) (Ioc 0 η))
    (hL : ∀ ε ∈ Ioc 0 η, ∀ v ∈ Ioo (0 : ℝ) 1, ∀ t,
      S ε t - pairReading ν α t ≤ 1 → armReading ν α v t - K * ε ^ δ / v ≤ S ε t) :
    ∃ q C : ℝ, 0 < q ∧ q < 1/32 ∧ 0 < C ∧
      LateLower (fun ε t => S ε t - pairReading ν α t) η C q := by
  obtain ⟨_,ht⟩ := transfers_of_magnetic hi hα h
  exact ht.lower hα' hA hB hη hη' hδ hK hm hL

end UniqueCFT.Selection.FiniteArm
end
