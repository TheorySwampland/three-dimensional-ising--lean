module

public import UniqueCFT.Lattice.ExternalField.PinFactor
public import UniqueCFT.Lattice.Mixing.Test
import Mathlib.Tactic.Ring

/-!
# Fixing a spin pattern in a finite Gibbs law

The partition weight of any single pattern is positive. The corresponding
conditional average is the limit of ordinary Gibbs averages in a diverging
signed field supported on the pinned block.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open scoped Classical
open Filter Topology ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS

variable {V : Type*}

/-- The event that the configuration has the prescribed restriction. -/
def patternEvent (U : Finset V) (w : ↥U → Bool) : Set (V → Bool) :=
  {σ | (fun x : ↥U => σ x.val) = w}

/-- Event membership is determined by the spins on the indicated block. -/
def EventLocal (S : Finset V) (A : Set (V → Bool)) : Prop :=
  ∀ σ τ, (∀ i ∈ S, σ i = τ i) → (σ ∈ A ↔ τ ∈ A)

theorem EventLocal.indicator {S : Finset V} {A : Set (V → Bool)} (h : EventLocal S A) :
    SpinLocal S (fun σ => if σ ∈ A then 1 else 0) := by
  intro σ τ he
  simp only [h σ τ he]

theorem patternEvent_local (U : Finset V) (w : ↥U → Bool) :
    EventLocal U (patternEvent U w) := by
  intro σ τ he
  have h : (fun x : ↥U => σ x.val) = (fun x : ↥U => τ x.val) :=
    funext fun x => he x.val x.property
  simp only [patternEvent, Set.mem_ofPred_eq, h]

variable [Fintype V]

/-- Mass with a prescribed pattern, retaining the original spin space. -/
def pinnedMass (J : V → V → ℝ) (g : V → ℝ) (U : Finset V)
    (w : ↥U → Bool) (σ : V → Bool) : ℝ :=
  if σ ∈ patternEvent U w then mass J g σ else 0

def pinnedPart (J : V → V → ℝ) (g : V → ℝ) (U : Finset V) (w : ↥U → Bool) : ℝ :=
  ∑ σ, pinnedMass J g U w σ

def pinnedAverage (J : V → V → ℝ) (g : V → ℝ) (U : Finset V) (w : ↥U → Bool)
    (F : (V → Bool) → ℝ) : ℝ :=
  (∑ σ, pinnedMass J g U w σ * F σ) / pinnedPart J g U w

/-- Direct event-sum formula for the conditional probability. -/
def pinnedProb (J : V → V → ℝ) (g : V → ℝ) (U : Finset V) (w : ↥U → Bool)
    (A : Set (V → Bool)) : ℝ :=
  (∑ σ, if σ ∈ patternEvent U w ∧ σ ∈ A then mass J g σ else 0) /
    (∑ σ, if σ ∈ patternEvent U w then mass J g σ else 0)

variable (J : V → V → ℝ) (g : V → ℝ) (U : Finset V) (w : ↥U → Bool)

theorem pinnedMass_nonneg (σ : V → Bool) : 0 ≤ pinnedMass J g U w σ := by
  unfold pinnedMass
  split
  · exact (mass_pos _ _ _).le
  · exact le_rfl

theorem pinnedPart_pos : 0 < pinnedPart J g U w := by
  have he : extendSpin U w ∈ patternEvent U w := by
    change (fun x : ↥U => extendSpin U w x.val) = w
    funext x
    simp [extendSpin, x.property]
  unfold pinnedPart
  exact Finset.sum_pos' (fun σ _ => pinnedMass_nonneg J g U w σ)
    ⟨extendSpin U w, Finset.mem_univ _, by simp [pinnedMass, he, mass_pos]⟩

theorem pinnedProb_eq_pinnedAverage (A : Set (V → Bool)) :
    pinnedProb J g U w A = pinnedAverage J g U w (fun σ => if σ ∈ A then 1 else 0) := by
  unfold pinnedProb pinnedAverage pinnedPart pinnedMass
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  by_cases hσ : σ ∈ patternEvent U w <;> by_cases hA : σ ∈ A <;> simp [hσ, hA]

theorem pinnedProb_nonneg (A : Set (V → Bool)) : 0 ≤ pinnedProb J g U w A := by
  refine div_nonneg (Finset.sum_nonneg fun σ _ => ?_) (pinnedPart_pos J g U w).le
  split
  · exact (mass_pos _ _ _).le
  · exact le_rfl

theorem pinnedProb_univ : pinnedProb J g U w Set.univ = 1 := by
  rw [pinnedProb_eq_pinnedAverage, pinnedAverage]
  simp only [Set.mem_univ, ↓reduceIte, mul_one]
  exact div_self (pinnedPart_pos J g U w).ne'

theorem tendsto_pinnedMass (σ : V → Bool) :
    Tendsto (fun t => Real.exp (-t * U.card) * mass J (g + patternField U w t) σ)
      atTop (𝓝 (pinnedMass J g U w σ)) := by
  have hl := (tendsto_const_nhds (x := mass J g σ)).mul (tendsto_pinFactor U w σ)
  rw [mul_ite, mul_one, mul_zero] at hl
  have he : (if (fun x : ↥U => σ x.val) = w then mass J g σ else 0) =
      pinnedMass J g U w σ := by
    by_cases h : (fun x : ↥U => σ x.val) = w <;> simp [pinnedMass, patternEvent, h]
  rw [he] at hl
  refine hl.congr fun t => ?_
  rw [mass_field_add, pinFactor]
  ring

theorem tendsto_pinnedAverage (F : (V → Bool) → ℝ) :
    Tendsto (fun t => average J (g + patternField U w t) F) atTop
      (𝓝 (pinnedAverage J g U w F)) := by
  have hd : Tendsto (fun t => Real.exp (-t * U.card) * part J (g + patternField U w t))
      atTop (𝓝 (pinnedPart J g U w)) := by
    simp only [part, pinnedPart, Finset.mul_sum]
    exact tendsto_finsetSum _ fun σ _ => tendsto_pinnedMass J g U w σ
  have hn : Tendsto (fun t => Real.exp (-t * U.card) *
      ∑ σ, mass J (g + patternField U w t) σ * F σ) atTop
      (𝓝 (∑ σ, pinnedMass J g U w σ * F σ)) := by
    simp only [Finset.mul_sum, ← mul_assoc]
    exact tendsto_finsetSum _ fun σ _ => (tendsto_pinnedMass J g U w σ).mul tendsto_const_nhds
  refine (hn.div hd (pinnedPart_pos J g U w).ne').congr fun t => ?_
  exact mul_div_mul_left _ _ (Real.exp_pos _).ne'

end UniqueCFT.Mixing
end
