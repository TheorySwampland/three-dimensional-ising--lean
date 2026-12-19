module

public import StressTensor.IsingIII.RealTime.Chain.Word
public import StressTensor.IsingIII.RealTime.Chain.Cut
public import StressTensor.IsingIII.RealTime.Translate
import Mathlib.Tactic.Linarith

/-! Arbitrary mixtures of stress and magnetization in Euclidean time.
Each shell radius is independent. Time order makes all the spatial
supports admissible without an additional restriction on the kernel. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Chain

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Radial (Ambient localSpace localSpace_mono)
open scoped InnerProductSpace ComplexConjugate

attribute [local instance] Wick.plane_le

variable {η : FieldLaw} {q : Point 2} {f : ℝ → Ambient η} {ρ l r : ℝ}

theorem shell_above (hf : Joint.ShellLaw q f) (hρ : 0 < ρ) (hl : ρ < q 0 - l) :
    f ρ ∈ localSpace η (above l) := by
  refine localSpace_mono η ?_ (hf.inside _ _ hρ hl)
  intro u hu
  have hs := (dist_le_pi_dist u q 0).trans_lt (Metric.mem_ball.mp hu)
  rw [Real.dist_eq] at hs
  change l < u 0
  linarith only [(abs_lt.mp hs).1]

theorem shell_below (hf : Joint.ShellLaw q f) (hρ : 0 < ρ) (hr : ρ < r - q 0) :
    f ρ ∈ localSpace η (below r) := by
  refine localSpace_mono η ?_ (hf.inside _ _ hρ hr)
  intro u hu
  have hs := (dist_le_pi_dist u q 0).trans_lt (Metric.mem_ball.mp hu)
  rw [Real.dist_eq] at hs
  change u 0 < r
  linarith only [(abs_lt.mp hs).2]

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
    (M : Unit.Model μ R p) (D : Source h p ha) {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ}
    {k m n : ℕ}

theorem slot_cap (x : Config 2 k) (y : Config 2 m) (A : Fin k → Tensor)
    (r : Fin k ⊕ Fin m → ℝ) (hr : ∀ j, 0 < r j) (j : Fin k ⊕ Fin m) :
    Joint.Capped (μ := Probe.law μ p) (D.data.slot x y A (r j) j) :=
  (D.coherent.slot x y A j).bound _ (hr j)

/-- One operator for the full ordered list, acting on the original
magnetic Hilbert space. The order is a bijection onto the labeled slots. -/
def mixed (x : Config 2 k) (y : Config 2 m) (A : Fin k → Tensor)
    (e : Fin n ≃ Fin k ⊕ Fin m) (b : Fin (n+1) → ℝ)
    (r : Fin k ⊕ Fin m → ℝ) (hr : ∀ j, 0 < r j) : GNS.space R →L[ℂ] GNS.space R :=
  word M (tangent h p ha) (F := fun i => D.data.slot x y A (r (e i)) (e i))
    (fun i => slot_cap D x y A r hr (e i)) b

theorem ordered_kernel (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2)
    (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) (x : Config 2 k) (y : Config 2 m)
    (A : Fin k → Tensor) (e : Fin n ≃ Fin k ⊕ Fin m) (b : Fin (n+1) → ℝ)
    (r : Fin k ⊕ Fin m → ℝ) (hr : Fits (Sum.elim x y) e b r) :
    ⟪GNS.vacuum R, mixed M D x y A e b r hr.pos (GNS.vacuum R)⟫_ℂ =
      (T.kernel k m x y A : ℂ) := by
  rw [mixed, word_vacuum M _ _ hr.between.increasing.monotone
    (fun i => shell_above (D.coherent.slot x y A (e i)) (hr.pos _) (hr.left i))
    (fun i => shell_below (D.coherent.slot x y A (e i)) (hr.pos _) (hr.right i)),
    D.separated hℓ hT x y A r hr.disjoint]
  apply congrArg Complex.ofReal
  apply integral_congr_ae
  exact Eventually.of_forall fun ω => e.prod_comp (fun j => D.data.slot x y A (r j) j ω)

/-- Sorting and all geometric choices require only distinct time coordinates.
The same order and cuts work for every polarization and realization. -/
theorem exists_mixed (x : Config 2 k) (y : Config 2 m)
    (ht : Function.Injective fun j => Sum.elim x y j 0) :
    ∃ (e : Fin (k+m) ≃ Fin k ⊕ Fin m) (b : Fin (k+m+1) → ℝ),
      Between (Sum.elim x y) e b ∧
      (∃ r, Fits (Sum.elim x y) e b r) ∧
      ∀ (r : Fin k ⊕ Fin m → ℝ) (hr : Fits (Sum.elim x y) e b r) (A : Fin k → Tensor)
        {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ}, 0 < ℓ.1 ∧ 0 < ℓ.2 →
        IsStressEnergyTensor ν z μ Δ ℓ T C →
        ⟪GNS.vacuum R, mixed M D x y A e b r hr.pos (GNS.vacuum R)⟫_ℂ =
          (T.kernel k m x y A : ℂ) := by
  obtain ⟨e, he⟩ := exists_order (q := Sum.elim x y) (n := k+m) (by simp) ht
  obtain ⟨b, hb⟩ := exists_cuts (q := Sum.elim x y) (e := e) he
  exact ⟨e, b, hb, hb.radii, fun r hr A _ _ _ hℓ hT => ordered_kernel M D hℓ hT x y A e b r hr⟩

end StressTensor.IsingIII.RealTime.Chain
end
