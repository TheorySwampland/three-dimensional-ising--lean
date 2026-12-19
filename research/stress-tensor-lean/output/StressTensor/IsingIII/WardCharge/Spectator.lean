module

public import StressTensor.IsingIII.WardCharge.Endpoint
public import StressTensor.IsingIII.WardCharge.Polarization

/-! Adding a stress spectator by magnetic fusion outside the charge.
The same compact law is applied to the charge and to the underlying
correlation. Both use the original realization and the same coefficient. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ContDiff

open DilationCharge MagneticPair

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {Δ C : ℝ} {ℓ : ℝ × ℝ} {T : StressInsertion}
    {k m : ℕ} {x : Config 2 k} {y : Config 2 m} {A : Fin k → Tensor}
    {χ : RealTest} {p q : Point 2} {c d : ℝ}

/-- Reduce one exterior stress to two new exterior magnetic points. -/
theorem add_spectator (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (hU : UniformFusion Δ T.kernel c) (hc : c ≠ 0)
    (hs : IsSeparated (Fin.cons q x) y) (hχ : HasCompactSupport (χ : Point 2 → ℝ))
    (hq : (χ : Point 2 → ℝ) =ᶠ[𝓝 q] fun _ => 0)
    (hx : ConstantNear χ x) (hy : ConstantNear χ y)
    (h : ∀ a b : Point 2, IsSeparated x (Fin.cons a (Fin.cons b y)) →
      ((χ : Point 2 → ℝ) =ᶠ[𝓝 a] fun _ => 0) → ((χ : Point 2 → ℝ) =ᶠ[𝓝 b] fun _ => 0) →
      charge T.kernel x (Fin.cons a (Fin.cons b y)) A χ p =
        d * T.kernel k (m + 2) x (Fin.cons a (Fin.cons b y)) A)
    (B : Tensor) :
    charge T.kernel (Fin.cons q x) y (Fin.cons B A) χ p =
      d * T.kernel (k + 1) m (Fin.cons q x) y (Fin.cons B A) := by
  have hw := separated_window hs (hx.cons hq) hy p
  refine integral_of_shear hs hT.symmetricTraceless hw
    (fun _ => integrand_integrable hT.smooth hχ hw _) ?_ B
  intro e f he hf
  have hscale (v : Point 2) (hv : radius v = 1) :
      ∀ᶠ r : ℝ in 𝓝[>] 0, chargePair Δ T.kernel x y A χ p q v r =
        d * normalizedPair Δ T.kernel x y A q v r := by
    filter_upwards [separated_ends hs hv, near_ends hq v] with r hr ht
    rw [chargePair, normalizedPair_eq, ends, h _ _ hr ht.1 ht.2, mul_left_comm]
  have h₁ := pair_charge_limit hT hU hs hχ (hx.cons hq) hy p A he hf
  have h₂ := (tendsto_pair hU hs A he hf).const_mul d
  apply mul_left_cancel₀ hc
  rw [mul_left_comm c d]
  refine tendsto_nhds_unique h₁ (h₂.congr' ?_)
  filter_upwards [hscale e he, hscale f hf] with r h₃ h₄
  rw [h₃, h₄, ← mul_sub, mul_div_assoc]

variable {a : Fin m}

theorem Marked.prepend (hm : Marked χ p y a) (hq : (χ : Point 2 → ℝ) =ᶠ[𝓝 q] fun _ => 0) :
    Marked χ p (Fin.cons q y) a.succ := by
  refine ⟨hm.1, hm.2.1, ?_⟩
  intro i hi
  cases i using Fin.cases with
  | zero => exact hq
  | succ i => exact hm.2.2 i (fun he => hi (congrArg Fin.succ he))

/-- Induct on the number of exterior stresses, leaving the number and
the label of the magnetic insertions arbitrary. -/
theorem mixed_marked (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (hU : UniformFusion Δ T.kernel c) (hc : c ≠ 0)
    (hs : IsSeparated x y) (hχ : HasCompactSupport (χ : Point 2 → ℝ))
    (hx : ∀ i, (χ : Point 2 → ℝ) =ᶠ[𝓝 (x i)] fun _ => 0)
    (hm : Marked χ p y a) (A : Fin k → Tensor) :
    charge T.kernel x y A χ p = Δ * T.kernel k m x y A := by
  induction k generalizing m with
  | zero =>
    have he : x = Fin.elim0 := funext fun i => Fin.elim0 i
    have ha : A = Fin.elim0 := funext fun i => Fin.elim0 i
    subst x A
    exact marked_magnetic hT hs hχ hm
  | succ k ih =>
    obtain ⟨q,x,rfl⟩ := Fin.exists_cons x
    obtain ⟨B,A,rfl⟩ := Fin.exists_cons A
    have ht (i : Fin k) : (χ : Point 2 → ℝ) =ᶠ[𝓝 (x i)] fun _ => 0 := hx i.succ
    refine add_spectator hT hU hc hs hχ (hx 0) (constantNear_zero ht) hm.constantNear ?_ B
    intro u v hs' hu hv
    exact ih hs' ht ((hm.prepend hv).prepend hu) A

end StressTensor.IsingIII.WardCharge
end
