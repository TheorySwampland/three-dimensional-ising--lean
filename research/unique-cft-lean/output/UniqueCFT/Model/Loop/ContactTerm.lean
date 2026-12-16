module

public import UniqueCFT.Model.Loop.ContactRing
public import UniqueCFT.Lattice.Curve.Seam
public import UniqueCFT.Lattice.Loop.ContactRatio

/-! Recovering the complete angular contact from the two separated
ordinary readings and the nine conditional readings. The latter are
computed on open differences, so the passage from sampled sets to
plane algebras does not require any treatment of spins on a seam. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Set Filter Real Pulse GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {N : ℕ → ℝ}
    {S : Finset Sweep.Site → ℝ} {R r : ℝ} {A B : Set ℂ}

def CutTransfer (S : Finset Sweep.Site → ℝ) (N : ℕ → ℝ) (Ω : H)
    (M : Set ℂ → VonNeumannAlgebra H) (A B : Set ℂ) :=
  Curve.Transfers S N Ω M (A ∩ B) (A \ closure B) (B \ closure A)

def cutInfo (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (A B : Set ℂ) : ℝ :=
  (Curve.charge Ω M (A ∩ B) (A \ closure B) (B \ closure A)).toReal

structure ContactCuts (S : Finset Sweep.Site → ℝ) (N : ℕ → ℝ) (Ω : H)
    (M : Set ℂ → VonNeumannAlgebra H) (R r : ℝ) : Prop where
  gap : CutTransfer S N Ω M (long₁ (R+r) r) (long₂ (R+r) r)
  step : ∀ j ∈ Finset.Ico 4 12, CutTransfer S N Ω M
    (stepFirst (R+r) r j) (stepSecond (R+r) r j)

structure ContactBound (S : Finset Sweep.Site → ℝ) (s R r C : ℝ) : Prop where
  gap : sampledGap S s R r ≤ C
  step : ∀ j ∈ Finset.Ico 4 12, sampledStep S s R r j ≤ C

def contactInfo (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (R r : ℝ) : ℝ :=
  quarterInfo Ω M (r/(R+r)) + ringInfo Ω M (r/(R+r)) -
    cutInfo Ω M (long₁ (R+r) r) (long₂ (R+r) r) -
    2 * ∑ j ∈ Finset.Ico (4 : ℕ) 12,
      (12-(j:ℝ)) * cutInfo Ω M (stepFirst (R+r) r j) (stepSecond (R+r) r j)

theorem ContactPair.sampledPair_limit (h : ContactPair A B) (hp : ∀ n, 0 < N n)
    (ht : CutTransfer S N Ω M A B) :
    Tendsto (fun n => sampledPair S (N n) A B) atTop (𝓝 (cutInfo Ω M A B)) := by
  apply ht.2.congr
  intro n
  exact (Curve.reading_cut S (hp n) h.first h.second h.bounded_first h.bounded_second
    h.cover_first h.cover_second).symm

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R' : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R'}

theorem sampledContact_limit (h : FixedArmLimit hμ hR α t) (hR' : 0 < R) (hr : 0 < r)
    (hg : Gap (R+r) r) (hq : r/(R+r) ∈ Ioo (0:ℝ) (2/3))
    (hu : ContinuousWithinAt
      (quarterInfo (GNS.vacuum R') (planeNet (completedGround hμ hR).net))
      (Ioo 0 (2/3)) (r/(R+r)))
    (hv : ContinuousWithinAt
      (ringInfo (GNS.vacuum R') (planeNet (completedGround hμ hR).net))
      (Ioo 0 (2/3)) (r/(R+r)))
    (ht : ContactCuts (planeEntropy ν) (exp ∘ t) (GNS.vacuum R')
      (planeNet (completedGround hμ hR).net) R r) :
    Tendsto (fun n => sampledContact (planeEntropy ν) (exp (t n)) R r) atTop
      (𝓝 (contactInfo (GNS.vacuum R') (planeNet (completedGround hμ hR).net) R r)) := by
  obtain ⟨_,hs⟩ := h.scale
  have hp (n) : 0 < (exp ∘ t) n := exp_pos _
  have h₁ := sampledQuarter_limit h.pairs (GNS.vacuum_information R').unit
    (GNS.reconstructed_scale hμ hR hs) (add_pos hR' hr) hq hu
  have h₂ := sampledRing_limit h hR' hr hq hv
  have h₃ := hg.contact_gap.sampledPair_limit hp ht.gap
  have h₄ := tendsto_finsetSum (Finset.Ico (4 : ℕ) 12) fun j hj =>
    ((hg.contact_step hj).sampledPair_limit hp (ht.step j hj)).const_mul (12-(j:ℝ))
  exact (((h₁.add h₂).sub h₃).sub (h₄.const_mul 2))

end UniqueCFT.Entropy.Sweep.ArcLoop
end
