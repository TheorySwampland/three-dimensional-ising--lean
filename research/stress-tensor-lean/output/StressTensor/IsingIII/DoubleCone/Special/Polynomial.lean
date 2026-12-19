module

public import StressTensor.IsingIII.DoubleCone.Special.Basic

/-! Quadratic interpolation of the moving-pole derivative. The three
charts need not contain the pole of the desired generator. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.Special

open Filter Set QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
open UniqueCFT UniqueCFT.GNS.Spectrum
open FieldIdentity (LocalWord)
open scoped Topology ContDiff InnerProductSpace SchwartzMap

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {n m : ℕ} {a r : ℝ} {i : Fin 3}
    {O P : Set (Point 2)} {x y : Point 2} {f : RealTest}
    {F : Fin n → RealTest} {G : Fin m → RealTest}

theorem density_interpolate (i : Fin 3) (a : ℝ) (x : Point 2) :
    density i 0 x = 3 * density i a x - 3 * density i (2*a) x + density i (3*a) x := by
  by_cases hi : i = 0 <;> simp [density, Ward.pairing, hi] <;> ring

theorem field_interpolate (i : Fin 3) (a : ℝ) (x : Point 2) :
    field i 0 x = (3 : ℝ) • field i a x - (3 : ℝ) • field i (2*a) x + field i (3*a) x := by
  funext j
  by_cases hi : i = 0 <;> simp [field, Ward.special, Ward.pairing, hi] <;> ring

theorem tangent_interpolate (Δ : ℝ) (i : Fin 3) (a : ℝ) (f : RealTest) (hf : HasCompactSupport ⇑f) :
    tangent Δ i 0 f hf = (3 : ℝ) • tangent Δ i a f hf -
      (3 : ℝ) • tangent Δ i (2*a) f hf + tangent Δ i (3*a) f hf := by
  apply SchwartzMap.ext
  intro x
  change variation Δ i 0 f x = 3 * variation Δ i a f x -
    3 * variation Δ i (2*a) f x + variation Δ i (3*a) f x
  unfold variation
  rw [field_interpolate i a x, density_interpolate i a x, map_add, map_sub, map_smul,
    map_smul, smul_eq_mul, smul_eq_mul]
  ring

def state (R : WightmanFamily 2) (F : Fin n → RealTest) := GNS.vector R (List.ofFn F)

def response (R : WightmanFamily 2) (Δ : ℝ) (i : Fin 3) (a : ℝ)
    (F : Fin n → RealTest) (hf : IsCompactFamily F) : GNS.space R :=
  ∑ j, state R (Function.update F j (tangent Δ i a (F j) (hf j)))

theorem response_interpolate (R : WightmanFamily 2) (Δ : ℝ) (i : Fin 3) (a : ℝ)
    (F : Fin n → RealTest) (hf : IsCompactFamily F) :
    response R Δ i 0 F hf = (3 : ℝ) • response R Δ i a F hf -
      (3 : ℝ) • response R Δ i (2*a) F hf + response R Δ i (3*a) F hf := by
  simp only [response, state, ← GNS.letterInsertion_apply, Finset.smul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tangent_interpolate Δ i a, map_add, map_sub, map_smul, map_smul]

def SkewAt (R : WightmanFamily 2) (Δ : ℝ) (i : Fin 3) (a : ℝ)
    (hf : IsCompactFamily F) (hg : IsCompactFamily G) : Prop :=
  ⟪state R F, response R Δ i a G hg⟫_ℂ = -⟪response R Δ i a F hf, state R G⟫_ℂ

theorem skew_interpolate {hf : IsCompactFamily F} {hg : IsCompactFamily G}
    (h₁ : SkewAt R Δ i a hf hg) (h₂ : SkewAt R Δ i (2*a) hf hg)
    (h₃ : SkewAt R Δ i (3*a) hf hg) : SkewAt R Δ i 0 hf hg := by
  unfold SkewAt at *
  rw [response_interpolate R Δ i a G hg, response_interpolate R Δ i a F hf]
  simp only [← Complex.coe_smul, inner_add_right, inner_add_left, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal, h₁, h₂, h₃]
  ring

#check @density_interpolate
#print axioms density_interpolate
#check @field_interpolate
#print axioms field_interpolate
#check @tangent_interpolate
#print axioms tangent_interpolate
#check @response_interpolate
#print axioms response_interpolate
#check @skew_interpolate
#print axioms skew_interpolate

end StressTensor.IsingIII.DoubleCone.Special
end
