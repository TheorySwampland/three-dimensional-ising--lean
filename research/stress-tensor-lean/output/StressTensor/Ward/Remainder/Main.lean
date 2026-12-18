module

public import StressTensor.Ward.Remainder.Convergence
import Mathlib.Tactic.Linarith

/-! The quadratic velocity with its linear scalar modulation and the
full remaining Taylor error both vanish in the ordered two-scale limit.
The two statements are precisely the last two cancellation fields. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward.Remainder

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open Affine.Locality (RawLocal)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {W : WightmanFamily 2}
    {μ : FieldLaw} {m : ℕ} {f : Fin m → RealTest} {Δ R : ℝ} {v : Fin 3 → RealTest}

theorem quadratic (h : IsMagneticCFTLimit ν z μ W Δ) (hraw : RawLocal ν 1 1)
    (hf : IsCompactFamily f) (hR : 16 ≤ R) (hv : Quadratic.Supported R v) :
    Vanishes (grid ν z f R (fun a => Ward.quadratic a Δ v)) := by
  obtain ⟨b,K,p,g⟩ := Affine.Exchange.exists_gain ν
  let e := min (p+1) (17/8)
  have h₁ : 2 < e := lt_min (by linarith [g.exponent]) (by norm_num)
  have h₂ : e < 9/4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  exact vanish_of_order h hf hR g (by linarith : 0 < e) h₂ (n := 1)
    (by norm_num; linarith) (size_nonneg v Δ 1)
    (fun a _ o => Or.inr ⟨quadratic_odd a Δ v o,min_le_left _ _⟩)
    (hv.quadratic_remote Δ) (fun _ ha o => quadratic_bound ha Δ v o)
    (fun _ ha o => Quadratic.quadratic_slope ha Δ v o)
    (fun _ hω hw => Quadratic.quadratic_tail hraw (by linarith) hω hw hv Δ)

theorem remainder (h : IsMagneticCFTLimit ν z μ W Δ) (hraw : RawLocal ν 1 1)
    (hf : IsCompactFamily f) (hR : 16 ≤ R) (hv : Quadratic.Supported R v) :
    Vanishes (grid ν z f R (fun a => Ward.remainder a Δ v)) := by
  obtain ⟨b,K,p,g⟩ := Affine.Exchange.exists_gain ν
  have he := zero_lt_one.trans g.exponent
  exact vanish_of_order h hf hR g he (by linarith [g.upper]) (n := 2)
    (by norm_num; linarith [g.exponent]) (size_nonneg v Δ 2)
    (fun _ _ _ => Or.inl le_rfl)
    (hv.remainder_remote Δ) (fun _ ha o => remainder_bound ha Δ v o)
    (fun _ ha o => Quadratic.remainder_slope ha Δ v o)
    (fun _ hω hw => Quadratic.remainder_tail hraw (by linarith) hω hw hv Δ)

end StressTensor.Ward.Remainder
end
