module

public import StressTensor.Affine.Exchange.Packet

/-! Pairing a local column against an arbitrary exterior cylinder.
The odd first order term gains one additional power from the mirror
estimate. The second order term already has two explicit powers. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Exchange

open MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D
open UniqueCFT.Mixing (SpinLocal)
open UniqueCFT.Report.Response (size size_nonneg)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate)

variable {ι : Type*} [Fintype ι]

/-- The centers include all grid offsets in the row direction. An
inversion can permute both the offset index and the coarse-cell index. -/
structure LocalColumn (ν : CriticalState) (r : ℕ) (y : Site) (x : ι → Site)
    (F : ι → Reading) : Prop where
  support : ∀ i, SpinLocal (translate y (box r)) (F i)
  even : ∀ i, EvenSpin (F i)
  zero : ∀ i, (∫ σ, F i σ ∂ν.val.toMeasure) = 0
  reflection : ∃ e : Equiv.Perm ι, (∀ i, x (e i) = y + (y-x i)) ∧
    ∀ i σ, F i (fun t => σ (y + (y-t))) = F (e i) σ

/-- A spatial first absolute moment at one truncation layer. -/
def cost (ν : CriticalState) (s : ℝ) (x : ι → Site) (y : Site) (F : ι → Reading) :=
  ∑ i, (‖offset s (x i) y‖ + ‖offset s (x i) y‖^2) * size ν (F i)

/-- The windowed column paired with an exterior test. -/
def response (ν : CriticalState) (ρ : Point 2 → ℝ) (R : ℝ) (x : ι → Site) (y : Site)
    (F : ι → Reading) (G : Reading) : ℝ :=
  ∑ i, (ρ (latticePoint R⁻¹ (x i)) - ρ (latticePoint R⁻¹ y)) * pairing ν (F i) G

variable {ν : CriticalState} {x : ι → Site} {y : Site} {F : ι → Reading}
    {r t b : ℕ} {s R K p C : ℝ} {G : Reading} {T : Finset Site}
    {ρ : Point 2 → ℝ}

theorem cost_nonneg (ν : CriticalState) (s : ℝ) (x : ι → Site) (y : Site) (F : ι → Reading) :
    0 ≤ cost ν s x y F :=
  Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (size_nonneg ν _)

theorem first_cost (h : LocalColumn ν r y x F) (hc : WindowBound ρ C) (s R : ℝ) :
    size ν (packet (fun i => first ρ s R (x i) y) F) ≤ C * cost ν s x y F := by
  refine packet_size_bound ν (g := fun i => ‖offset s (x i) y‖) h.support
    (fun i => hc.first_le s R (x i) y) hc.nonneg ?_
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (size_nonneg ν _)

theorem remainder_cost (h : LocalColumn ν r y x F) (hc : WindowBound ρ C)
    (hs : 0 < s) (R : ℝ) :
    size ν (packet (fun i => remainder ρ s R (x i) y) F) ≤
      C * (s/R)^2 * cost ν s x y F := by
  refine packet_size_bound ν (g := fun i => ‖offset s (x i) y‖^2) h.support
    (fun i => hc.remainder_le hs R (x i) y) (mul_nonneg hc.nonneg (sq_nonneg _)) ?_
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg _)) (size_nonneg ν _)

theorem layer_bound (gain : Gain ν b K p) (h : LocalColumn ν r y x F)
    (hr : 0 < r) (ht : b*r ≤ t)
    (hg : SpinLocal T G) (hT : ∀ i ∈ T, t ≤ latticeRadius (i-y))
    (hc : WindowBound ρ C) (hs : 0 < s) (hR : 0 < R) :
    |response ν ρ R x y F G| ≤
      K * C * ((s/R) * ((r:ℝ)/t) ^ (p+1) + (s/R)^2 * ((r:ℝ)/t) ^ p) *
        cost ν s x y F * size ν G := by
  let u i := first ρ s R (x i) y
  let v i := remainder ρ s R (x i) y
  let w i := ρ (latticePoint R⁻¹ (x i)) - ρ (latticePoint R⁻¹ y)
  have hw (i) : w i = s/R * u i + v i := by unfold w u v remainder; ring
  obtain ⟨e,hx,hf⟩ := h.reflection
  have h₁ := gain.odd y r t hr ht T hT _ G (packet_local u h.support) hg
    (packet_even u h.even) (first_inversion ρ s R x y e hx hf)
  have h₂ := gain.plain y r t hr ht T hT _ G (packet_local v h.support) hg
    (packet_even v h.even) (packet_mean v h.support h.zero)
  have hK := gain.pos
  have hG := size_nonneg ν G
  have h₁' := h₁.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (first_cost h hc s R) (by positivity)) hG)
  have h₂' := h₂.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (remainder_cost h hc hs R) (by positivity)) hG)
  change |∑ i, w i * pairing ν (F i) G| ≤ _
  rw [← packet_pair ν w h.support hg, packet_split_pair ν w u v (s/R) hw h.support hg]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_pos (div_pos hs hR)]
  exact (add_le_add (mul_le_mul_of_nonneg_left h₁' (div_pos hs hR).le) h₂').trans_eq
    (by ring)

end StressTensor.Affine.Exchange
end
