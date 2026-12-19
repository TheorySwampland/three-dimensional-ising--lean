module

public import StressTensor.IsingIII.WardCharge.Ward

/-! The marked magnetic endpoint is stationary under the local dilation.
Its divergence is three. Every spectator has zero velocity and divergence. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ContDiff

open DilationCharge

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {Δ C : ℝ} {ℓ : ℝ × ℝ} {T : StressInsertion}
    {m k : ℕ} {χ : RealTest} {p : Point 2} {x : Config 2 k} {y : Config 2 m}

/-- Local constancy at every listed point, with possibly different values. -/
def ConstantNear (χ : RealTest) (x : Config 2 k) : Prop :=
  ∀ i, ∃ c : ℝ, (χ : Point 2 → ℝ) =ᶠ[𝓝 (x i)] fun _ => c

theorem constantNear_zero
    (h : ∀ i, (χ : Point 2 → ℝ) =ᶠ[𝓝 (x i)] fun _ => 0) : ConstantNear χ x :=
  fun i => ⟨0, h i⟩

theorem ConstantNear.cons (h : ConstantNear χ x) {c : ℝ}
    (hp : (χ : Point 2 → ℝ) =ᶠ[𝓝 p] fun _ => c) : ConstantNear χ (Fin.cons p x) := by
  intro i
  cases i using Fin.cases with
  | zero => exact ⟨c,hp⟩
  | succ i => exact h i

theorem separated_window (hs : IsSeparated x y) (hx : ConstantNear χ x)
    (hy : ConstantNear χ y) (p : Point 2) :
    ∀ u ∈ tsupport (strainWindow χ p), IsSeparated (Fin.cons u x) y := by
  intro u hu
  refine Conservation.head_separated_iff.mpr ⟨hs, ?_, ?_⟩
  · intro i hi
    exact outside_window p (hx i).choose_spec (hi.symm ▸ hu)
  · intro i hi
    exact outside_window p (hy i).choose_spec (hi.symm ▸ hu)

/-- Keeping the label arbitrary allows the addition of magnetic pairs
at the front of the tuple without moving the marked point. -/
def Marked (χ : RealTest) (p : Point 2) (y : Config 2 m) (a : Fin m) : Prop :=
  y a = p ∧ ((χ : Point 2 → ℝ) =ᶠ[𝓝 p] fun _ => 1) ∧
    ∀ i, i ≠ a → (χ : Point 2 → ℝ) =ᶠ[𝓝 (y i)] fun _ => 0

theorem marked_head (hχ : IsCutoff χ p x y) : Marked χ p (Fin.cons p y) 0 := by
  refine ⟨Fin.cons_zero _ _, hχ.2.1, ?_⟩
  intro i hi
  cases i using Fin.cases with
  | zero => exact (hi rfl).elim
  | succ i => exact hχ.2.2.2 i

variable {a : Fin m}

theorem Marked.constantNear (h : Marked χ p y a) : ConstantNear χ y := by
  intro i
  by_cases hi : i = a
  · rw [hi,h.1]
    exact ⟨1,h.2.1⟩
  exact ⟨0,h.2.2 i hi⟩

theorem Marked.action_eq (h : Marked χ p y a) (hc : HasCompactSupport (χ : Point 2 → ℝ))
    (Δ : ℝ) (S : Config 2 m → ℝ) :
    action Δ (velocity χ p hc) S y = Δ * S y := by
  have hm : motion (velocity χ p hc) y = 0 := by
    funext i j
    by_cases hi : i = a
    · simp only [motion, velocity_apply, hi, h.1, sub_self, zero_mul, Pi.zero_apply]
    simp only [motion, velocity_apply, (h.2.2 i hi).eq_of_nhds, mul_zero, Pi.zero_apply]
  have hd : (∑ i, divergence (velocity χ p hc) (y i)) = 3 := by
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    · rw [h.1, divergence_local hc p h.2.1, mul_one]
    intro i _ hi
    rw [divergence_local hc p (h.2.2 i hi), mul_zero]
  rw [action, hm, map_zero, zero_add, hd, div_mul_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)]

/-- Single magnetic charge at any label in a purely magnetic background. -/
theorem marked_magnetic (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (hs : IsSeparated (k := 0) Fin.elim0 y)
    (hc : HasCompactSupport (χ : Point 2 → ℝ)) (h : Marked χ p y a) :
    charge (k := 0) T.kernel Fin.elim0 y Fin.elim0 χ p =
      Δ * T.kernel 0 m Fin.elim0 y Fin.elim0 := by
  have hw := separated_window hs (fun i => Fin.elim0 i) h.constantNear p
  exact (charge_action hT hc (separated_iff.mp hs).2.1 hw).trans (h.action_eq hc Δ _)

end StressTensor.IsingIII.WardCharge
end

namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.DilationCharge

open QFTInfra.Foundation Filter MeasureTheory
open StressTensor.IsingIII.WardCharge
open scoped Topology

/-- A dilation about one magnetic insertion reads its dimension in any
separated magnetic product of the given realization. -/
theorem magnetic_dilation_charge (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (Δ : ℝ) (ℓ : ℝ × ℝ) (T : StressInsertion) (C : ℝ)
    (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    {m : ℕ} (p : Point 2) (y : Config 2 m) (hs : IsSeparated (k := 0) Fin.elim0 (Fin.cons p y))
    (χ : RealTest) (hχ : IsCutoff (k := 0) χ p Fin.elim0 y) :
    Integrable (integrand (k := 0) T.kernel Fin.elim0 (Fin.cons p y) Fin.elim0 χ p) volume ∧
    (∫ u, integrand (k := 0) T.kernel Fin.elim0 (Fin.cons p y) Fin.elim0 χ p u) =
      Δ * T.kernel 0 (m + 1) Fin.elim0 (Fin.cons p y) Fin.elim0 := by
  have hm := marked_head hχ
  have hw := separated_window hs (constantNear_zero hχ.2.2.1) hm.constantNear p
  exact ⟨integrand_integrable hT.smooth hχ.1 hw Fin.elim0, marked_magnetic hT hs hχ.1 hm⟩

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.DilationCharge
