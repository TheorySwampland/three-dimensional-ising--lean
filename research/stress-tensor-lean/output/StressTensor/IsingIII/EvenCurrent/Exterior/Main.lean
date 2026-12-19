module

public import StressTensor.IsingIII.EvenCurrent.Exterior.Scale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! For a conserved current of degree greater than two, the exterior
flux is zero. A nonzero constant value would grow without bound under
the rescaling estimate. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenCurrent

open Filter MeasureTheory UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.RadialSpin
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {d s B R L : ℝ} {J : Odd.Field μ} {χ : RealTest} {F : Ambient μ}

/-- A sufficiently large outer shell contributes no flux against a
bounded interior observation and the constant exterior reading. -/
theorem exterior_zero (hJ : Odd.Conserved hμ hcf.1 d J) (hd : 2 < d) (hχ : Odd.Cutoff χ)
    (hs : 0 < s) (hB : 0 < B) (hb : Bounded F) (hF : F ∈ localSpace μ (inside B))
    (hR : 0 < R) (hBR : 16 * B < R) (hsR : 1024 * s < R) (j : Fin 3) :
    Odd.moment hμ hcf.1 d J s (Odd.rescale χ 0 R hχ.compact hR) F
      (Lp.const 2 μ.toMeasure (1 : ℝ)) (fun _ => 1) j = 0 := by
  let G : Ambient μ := Lp.const 2 μ.toMeasure (1 : ℝ)
  let M := Odd.moment hμ hcf.1 d J s (Odd.rescale χ 0 R hχ.compact hR) F G (fun _ => 1) j
  change M = 0
  obtain ⟨C, hC⟩ := exterior_bound hμ hcf hJ hχ
    (show (0 : ℝ) < 1/1024 by norm_num) F G j
  by_contra hne
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hd)).atTop_mul_const (norm_pos_iff.mpr hne)
  obtain ⟨L, hlarge, hRL⟩ := ((ht.eventually (eventually_gt_atTop C)).and
    (eventually_ge_atTop R)).exists
  have hBL := hBR.trans_le hRL
  have hL : 0 < L := (mul_pos (by norm_num : (0 : ℝ) < 16) hB).trans hBL
  have he : M = Odd.moment hμ hcf.1 d J (L * (1/1024))
      (Odd.rescale χ 0 L hχ.compact hL) F G (fun _ => 1) j :=
    (exterior_compare hμ hcf hJ hχ hs hb hF hR hBR hsR hL hRL j).trans
      (exterior_radius hμ hcf hJ hχ hs hF hL hBL (hsR.trans_le hRL) j)
  change C < L ^ (d - 2) * ‖M‖ at hlarge
  rw [he] at hlarge
  exact hlarge.not_ge (hC L hL)

end StressTensor.IsingIII.EvenCurrent
end
