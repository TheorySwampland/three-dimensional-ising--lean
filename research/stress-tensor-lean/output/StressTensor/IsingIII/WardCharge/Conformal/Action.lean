module

public import StressTensor.IsingIII.WardCharge.Conformal.Window
public import StressTensor.IsingIII.WardCharge.Conformal.Orbit

/-! A local Ward action for cutoffs taking arbitrary constant values
near the insertions. This form is stable under subtraction of a cutoff
equal to one on the whole configuration. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Conformal

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConformalCharge
open scoped Topology ContDiff

variable {k m : ℕ} {x : Config 2 k} {y : Config 2 m} {q e f : Point 2}
    {χ : RealTest} {g : Generator} {K : MixedKernel} {Δ c : ℝ}

abbrev Position (k m : ℕ) := Config 2 k × Config 2 m

def value (K : MixedKernel) (A : Fin k → Tensor) (z : Position k m) : ℝ :=
  K k m z.1 z.2 A

def drift (g : Generator) (χ : RealTest) (z : Position k m) : Position k m :=
  (fun i => χ (z.1 i) • ConformalCharge.velocity g (z.1 i),
   fun j => χ (z.2 j) • ConformalCharge.velocity g (z.2 j))

def weight (Δ : ℝ) (g : Generator) (χ : RealTest) (x : Config 2 k) (y : Config 2 m) : ℝ :=
  3 * (∑ i, χ (x i) * dilation g (x i)) + Δ * (∑ j, χ (y j) * dilation g (y j))

def spinAt (g : Generator) (x : Config 2 k) (A : Fin k → Tensor) (i : Fin k) :
    Fin k → Tensor :=
  Function.update A i (rotation g (x i) * A i - A i * rotation g (x i))

/-- The two zeroth-order contributions are the scalar weight and the
infinitesimal rotation of both tensor indices. -/
def potential (Δ : ℝ) (K : MixedKernel) (x : Config 2 k) (y : Config 2 m)
    (A : Fin k → Tensor) (g : Generator) (χ : RealTest) : ℝ :=
  weight Δ g χ x y * K k m x y A + ∑ i, χ (x i) * K k m x y (spinAt g x A i)

def localAction (Δ : ℝ) (K : MixedKernel) (x : Config 2 k) (y : Config 2 m)
    (A : Fin k → Tensor) (g : Generator) (χ : RealTest) : ℝ :=
  fderiv ℝ (value K A) (x,y) (drift g χ (x,y)) + potential Δ K x y A g χ

/-- Ward identity at fixed stress order, for every number of magnetic
points. No condition on a cutoff away from the specified germs is needed
beyond smoothness and compact support. -/
def LocalWard (Δ : ℝ) (K : MixedKernel) (k : ℕ) : Prop :=
  ∀ {m : ℕ} (x : Config 2 k) (y : Config 2 m), IsSeparated x y →
    ∀ (A : Fin k → Tensor) (g : Generator) (χ : RealTest),
      HasCompactSupport (χ : Point 2 → ℝ) → ConstantNear χ x → ConstantNear χ y →
        charge K x y A g χ = localAction Δ K x y A g χ

theorem value_smooth (hK : IsSmoothOffDiagonal K) (hs : IsSeparated x y) (A : Fin k → Tensor) :
    ContDiffAt ℝ ∞ (value (m := m) K A) (x,y) :=
  (hK k m A).contDiffAt ((separated_open k m).mem_nhds hs)

theorem drift_smooth (g : Generator) (χ : RealTest) : ContDiff ℝ ∞ (drift (k := k) (m := m) g χ) := by
  have hv : ContDiff ℝ ∞ (fun u => χ u • ConformalCharge.velocity g u) :=
    χ.smooth'.smul (velocity_smooth g)
  exact (contDiff_pi.mpr fun i => hv.comp ((contDiff_apply ℝ _ i).comp contDiff_fst)).prodMk
    (contDiff_pi.mpr fun j => hv.comp ((contDiff_apply ℝ _ j).comp contDiff_snd))

theorem spinAt_cons (g : Generator) (q : Point 2) (x : Config 2 k) (B : Tensor)
    (A : Fin k → Tensor) (i : Fin k) :
    spinAt g (Fin.cons q x) (Fin.cons B A) i.succ = Fin.cons B (spinAt g x A i) := by
  funext j
  cases j using Fin.cases with
  | zero => rw [spinAt, Function.update_of_ne (Ne.symm (Fin.succ_ne_zero i)),
      Fin.cons_zero, Fin.cons_zero]
  | succ j =>
    by_cases h : j = i
    · subst j
      simp [spinAt]
    simp [spinAt, h]

theorem localAction_global (Δ : ℝ) (K : MixedKernel) (A : Fin k → Tensor) (g : Generator)
    (hx : ∀ i, χ (x i) = 1) (hy : ∀ j, χ (y j) = 1) :
    localAction Δ K x y A g χ = globalAction Δ K g x y A := by
  simp only [localAction, drift, potential, weight, spinAt, globalAction, hx, hy,
    one_smul, one_mul, Function.comp_def, add_assoc]
  rfl

end StressTensor.IsingIII.WardCharge.Conformal
end
