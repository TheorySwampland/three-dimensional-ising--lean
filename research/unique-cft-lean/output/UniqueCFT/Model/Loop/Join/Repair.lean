module

public import UniqueCFT.Model.Loop.Join.Inside
public import UniqueCFT.Model.Loop.Join.Opposite
public import UniqueCFT.Model.Loop.Join.Exit
public import UniqueCFT.Model.Loop.Splice.Upper
import Mathlib.Tactic.Linarith

/-! The common multiplier for the two physical repairs can be chosen
solely by the lower same-sign contact. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Set Filter MeasureTheory Real Entropy Entropy.Sweep GNS.Spectrum Selection
open Selection.Loop Selection.Loop.Join Selection.FiniteArm
open Entropy.Repair.Join Entropy.Repair.Join.Half
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {P : AngularProfile}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}
    {Ω : Type*} [MeasurableSpace Ω] {Q : AngularProbe P Ω}
    {A q c C m : ℝ} {T k : ℕ → ℕ}

theorem repair_of_splice (h : FixedArmLimit hμ hR P.α t) (hα : 0 < P.α)
    (d : LoopData P (planeEntropy ν) (log 2)) (hl : Q.localRadii) (hs : Q.innerSupport)
    (ha : AngularProbe.ArmBudget ν P C) (hr : RetainedLimit ν P C t)
    (he : Q.Endpoint T (fun i => pairWork ν (P.scale i)) k t)
    (hw : WorkControl P T A q c (fun i => pairWork ν (P.scale i)))
    (hu : SpliceControl hμ hR P.α)
    (hlow : ∃ K : ℝ, 1 ≤ K ∧ ∀ m ∈ ({K,2*K} : Set ℝ), ∀ b : RepairAperture P,
      b.angle =ᶠ[atTop] (fun i => m * P.scale i) →
      VanishingMajorant iteratedTail (Q.law t) (Q.lowerPrice d b t)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ m ∈ ({K,2*K} : Set ℝ), ∀ b : RepairAperture P,
      b.angle =ᶠ[atTop] (fun i => m * P.scale i) →
      VanishingMajorant iteratedTail (Q.law t) (Q.repairPrice d b t) := by
  obtain ⟨K,hK,h₀⟩ := hlow
  refine ⟨K,hK,?_⟩
  intro m hm b hb
  have hm' : 1 ≤ m := by
    simp only [mem_insert_iff,mem_singleton_iff] at hm
    rcases hm with rfl|rfl <;> linarith only [hK]
  exact AngularProbe.repairPrice_small (h₀ _ hm b hb)
    (h.opposite_of_splice hα d hl hu hm' b hb)
    (h.exit_of_splice hα d hl hu hm' b hb)
    (h.inside_of_splice hα d hl hs ha hr he hw hu hm' b hb)

theorem shape_of_splice (h : FixedArmLimit hμ hR P.α t) (hα : 0 < P.α)
    (d : LoopData P (planeEntropy ν) (log 2)) (hl : Q.localRadii) (hs : Q.innerSupport)
    (ha : AngularProbe.ArmBudget ν P C) (hr : RetainedLimit ν P C t)
    (he : Q.Endpoint T (fun i => pairWork ν (P.scale i)) k t)
    (hw : WorkControl P T A q c (fun i => pairWork ν (P.scale i)))
    (hu : SpliceControl hμ hR P.α)
    (hlow : ∃ K : ℝ, 1 ≤ K ∧ ∀ m ∈ ({K,2*K} : Set ℝ), ∀ b : RepairAperture P,
      b.angle =ᶠ[atTop] (fun i => m * P.scale i) →
      VanishingMajorant iteratedTail (Q.law t) (Q.lowerPrice d b t))
    (hc : Q.CollarBound d t) : Q.ShapeLimit d t :=
  ⟨h.upper_of_splice hα d hl hu,h.repair_of_splice hα d hl hs ha hr he hw hu hlow,hc⟩

end UniqueCFT.FixedArmLimit
end
