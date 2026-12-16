module

public import UniqueCFT.Lattice.Report.Response.Block.Cost
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Ring

/-! Uniform row sums of the covariance matrix for translates of a fixed
local reading with zero magnetic coefficient. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Response.Block

open MeasureTheory Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- Choose the constants once for the critical state and its magnetic
functional. They are independent of every subsequent report. -/
structure Parameter (ν : CriticalState) (L : Functional) where
  b : ℕ
  C : ℝ
  ζ : ℝ
  K : ℝ
  hb : 2 ≤ b
  hc : 0 < C
  hζ : 0 < ζ
  hk : 0 < K
  main : Principal ν L b C ζ
  axial : Axial ν K

variable {ν : CriticalState} {L : Functional} {s n : ℕ} {i : Site}
    {F : SpinConfiguration → ℝ} {S : Finset Site} {K M : ℝ}

theorem exists_parameter (h : Magnetic ν L K) (hd : SignedDeterminant ν) :
    Nonempty (Parameter ν L) := by
  obtain ⟨b,C,ζ,hb,hc,hζ,hl⟩ := h.principal hd
  obtain ⟨k,hk,ha⟩ := exists_axial ν
  exact ⟨⟨b,C,ζ,k,hb,hc,hζ,hk,hl,ha⟩⟩

namespace Parameter

variable (P : Parameter ν L)

def exponent := min P.ζ (1/2)

theorem exponent_pos : 0 < P.exponent := lt_min P.hζ (by norm_num)

theorem exponent_le : P.exponent ≤ 1/2 := min_le_right _ _

def rowConstant := 200 * pairConstant P.K P.C P.b * ((P.b : ℝ)+4)

theorem rowConstant_pos : 0 < P.rowConstant := by
  have := pairConstant_pos P.hk P.hc P.b
  unfold rowConstant
  positivity

theorem row (hs : 0 < s) (hn : 0 < n) (hi : i ∈ box n) (hS : S ⊆ box n)
    (hf : SpinLocal (box s) F) (hF : L F = 0) (hM : 0 < M)
    (he : (∫ σ, F σ ^ 2 ∂ν.val.toMeasure) ≤ M ^ 2) :
    ∑ j ∈ S, |spinCov ν F (shiftReading (s • (j-i)) F)| * axialCorrelation ν s ≤
      P.rowConstant * M^2 * n^3 * axialCorrelation ν (s*n) * (n:ℝ)^(-P.exponent) := by
  let d := pairConstant P.K P.C P.b * M^2 * n^2 * axialCorrelation ν (s*n)
  have hd : 0 ≤ d := by
    have := pairConstant_pos P.hk P.hc P.b
    have := axial_pos ν (s*n)
    unfold d
    positivity
  refine (sum_shells (v := fun m => d * charge P.b n P.exponent m) hi hS
    (fun _ => mul_nonneg hd (charge_nonneg _ _ _ _)) ?_).trans ?_
  · exact fun j hj => pair_cost P.main P.hb P.hc P.hζ (min_le_left _ _) P.hk P.axial
      hs hn (halfRadius_le hi (hS hj)) hf hF hM he
  · rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (sum_charge P.b hn P.exponent_le) hd) (by norm_num : (0:ℝ) ≤ 200)).trans_eq ?_
    unfold d rowConstant
    ring

end Parameter

def sample (s : ℕ) (S : Finset Site) (w : Site → ℝ)
    (F : SpinConfiguration → ℝ) (σ : SpinConfiguration) :=
  ∑ i ∈ S, w i * shiftReading (s • i) F σ

theorem sample_local (s : ℕ) (S : Finset Site) (w : Site → ℝ) (hf : SpinLocal (box s) F) :
    SpinLocal (S.biUnion fun i => Grid.translate (s • i) (box s)) (sample s S w F) := by
  intro σ τ h
  refine Finset.sum_congr rfl fun i hi => congrArg (w i * ·) ?_
  exact hf.shift _ σ τ (fun x hx => h x (Finset.mem_biUnion.mpr ⟨i,hi,hx⟩))

theorem sample_second (s : ℕ) (S : Finset Site) (w : Site → ℝ) (hf : SpinLocal (box s) F)
    (hc : (∫ σ, F σ ∂ν.val.toMeasure) = 0) :
    (∫ σ, sample s S w F σ ^ 2 ∂ν.val.toMeasure) =
      ∑ i ∈ S, ∑ j ∈ S, w i * w j * spinCov ν F (shiftReading (s • (j-i)) F) := by
  have hs (i j : Site) :
      (∫ σ, shiftReading (s • i) F σ * shiftReading (s • j) F σ ∂ν.val.toMeasure) =
        spinCov ν F (shiftReading (s • (j-i)) F) := by
    rw [spinCov,hc,zero_mul,sub_zero]
    simpa only [shiftReading,smul_sub,add_assoc,sub_add_cancel] using
      (hf.product (hf.shift (s • (j-i)))).integral_translate ν (s • i)
  have hv (i j : Site) : Integrable (fun σ =>
      w i * shiftReading (s • i) F σ * (w j * shiftReading (s • j) F σ)) ν.val.toMeasure := by
    simp_rw [mul_mul_mul_comm (w i) _ (w j)]
    exact (((hf.shift _).product (hf.shift _)).integrable ν.val).const_mul _
  simp only [sample,sq,Finset.sum_mul_sum]
  rw [integral_finsetSum S (fun i _ => integrable_finsetSum S (fun j _ => hv i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum S (fun j _ => hv i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hs, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_mul_mul_comm _ _ _ _)

end UniqueCFT.Report.Response.Block
end
