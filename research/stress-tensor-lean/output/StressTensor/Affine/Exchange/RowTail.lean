module

public import StressTensor.Affine.Exchange.Tail

/-! The fine-offset argument is independent of the orientation of the
first grid. This form also applies to a rotated physical frame. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Exchange

open QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Mixing (SpinLocal shiftReading)
open UniqueCFT.Report.Response (size)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate translate_zero)

structure RowDecay (ν : CriticalState) (t : ℕ) (B : ℝ)
    (row : Finset Site → Site → Reading) : Prop where
  nonneg : 0 ≤ B
  spatial : ∀ n : ℕ, 1 ≤ n → ∀ x : Site,
    (1 + ‖offset t x 0‖)^12 * size ν (row (box (n*t)) x) ≤ B
  shrink : ∀ n : ℕ, 4 ≤ n → ∀ x : Site,
    4*latticeRadius x ≤ n*t → ∀ (y : Site) (l : ℕ), 4*latticeRadius y ≤ 3*l →
    box (n*t) ⊆ translate y (box l) →
    (n:ℝ)^12 * size ν (row (translate y (box l)) x - row (box (n*t)) x) ≤ B

variable {ν : CriticalState} {t : ℕ} {B : ℝ} {row : Finset Site → Site → Reading}

def rowSlice (row : Finset Site → Site → Reading) (t n : ℕ) (x : Site) : Reading :=
  if n = 0 then 0 else row (box (n*t)) x

theorem RowDecay.weighted (h : RowDecay ν t B row)
    (hl : ∀ r L, LocalColumn ν r 0 (fun i : ↥(box L) => i.val)
      (fun i => row (box r) i.val)) :
    WeightedRows ν .grid t B (rowSlice row t) := by
  refine ⟨h.nonneg,fun _ => by simp [rowSlice],?_,?_,?_⟩
  · intro n i
    rw [rowSlice]
    split
    · exact fun _ _ _ => rfl
    simpa only [translate_zero] using (hl (n*t) (latticeRadius i)).support
      ⟨i,mem_box_iff_latticeRadius_le.mpr le_rfl⟩
  · intro n i
    rw [rowSlice]
    split
    · simpa only [size, Pi.zero_apply, abs_zero, MeasureTheory.integral_zero, mul_zero]
        using h.nonneg
    simpa only [distance, Mode.step, one_smul] using h.spatial n (by omega) i
  intro n hn i hi
  have hz : latticeRadius (0:Site) = 0 := by
    simpa only [zero_smul, zero_mul] using UniqueCFT.Report.Seam.radius_mul 0 (0:Site)
  have ht : box (n*t) ⊆ translate 0 (box ((n+1)*t)) := by
    rw [translate_zero]
    exact fun _ e => mem_box_iff_latticeRadius_le.mpr
      ((mem_box_iff_latticeRadius_le.mp e).trans (Nat.mul_le_mul_right t (Nat.le_succ n)))
  simp only [Mode.step, one_smul] at hi
  simpa only [increment,rowSlice,ite_eq_right (by omega : n+1 ≠ 0),
    ite_eq_right (by omega : n ≠ 0),translate_zero] using
    h.shrink n hn i hi 0 _ (by rw [hz]; omega) ht

variable {y : Site} {R K p C : ℝ} {b q N : ℕ} {G : Reading}
    {T : Finset Site} {ρ : Point 2 → ℝ}

theorem RowDecay.column_bound (h : RowDecay ν t B row)
    (hl : ∀ r L, LocalColumn ν r 0 (fun i : ↥(box L) => i.val)
      (fun i => row (box r) i.val))
    (ht : 0 < t) (gain : Gain ν b K p) (hc : WindowBound ρ C)
    (hR : 0 < R) (hq : R ≤ 8 * q) (hN : 0 < N) (hscale : b*(N*t) ≤ q)
    (hg : SpinLocal T G) (hT : ∀ i ∈ T, q ≤ latticeRadius (i-y)) (L : ℕ) :
    |response ν ρ R (fun i : ↥(box L) => i.val + y) y
      (fun i => shiftReading y (row (box (N*t)) i.val)) G| ≤
      2*K*C*((t:ℝ)/R)^(p+2) * size ν G * (allowance B * (t:ℝ)^3) := by
  have hv (n : ℕ) : LocalColumn ν (n*t) 0 (fun i : ↥(box L) => Mode.grid.step t • i.val)
      (fun i => rowSlice row t n i.val) := by
    have he := hl (n*t) L
    by_cases hn : n = 0
    · simpa only [Mode.step,one_smul,rowSlice,ite_eq_left hn,sub_self] using
        he.sub he le_rfl (fun i j e => Subtype.ext e)
    simpa only [Mode.step,one_smul,rowSlice,ite_eq_right hn] using he
  simpa only [Mode.step,Mode.mass,one_smul,rowSlice,ite_eq_right hN.ne'] using
    (h.weighted hl).column_bound ht gain hc hR hq hscale hg hT L hv

end StressTensor.Affine.Exchange
end
