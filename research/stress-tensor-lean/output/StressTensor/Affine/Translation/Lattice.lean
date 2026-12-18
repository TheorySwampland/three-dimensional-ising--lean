module

public import StressTensor.Affine.Translation.Compression
public import StressTensor.Affine.Translation.Geometry
public import StressTensor.Affine.Amplified.Input

/-! Specialize compression to the actual masked Ising observation.
The spin test can be chosen as the sign of the entire noise average. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Translation

open MeasureTheory ProbabilityTheory QFTModel.Ising3D
open UniqueCFT.Observation UniqueCFT.Observation.Mixture
open UniqueCFT.Report.Response (size)
open StressTensor.Affine.Amplified

variable {ν : CriticalState} {D : Finset Site} {b : Site → ℝ} {S : Finset ↥D}
    {s K H A t J ρ d C : ℝ} {e : Fin 3} {L : ℕ}
    {κ : Type} [DecidableEq κ] [Fintype κ] {π : ↥D → κ}

def masked (D : Finset Site) (b : Site → ℝ) (S : Finset ↥D) (ω : State D) :=
  select S (signal D b ω) 0

theorem size_of_reading {R : ℝ}
    (hb : ∀ g : State D → ℝ, (∀ i, |g i| ≤ 1) →
      |reading (prior ν D) (signal D b) (direction D b (translation s e) 0)
        (masked D b S) g| ≤ R) :
    size ν (meanScore ν D b (translation s e) 0 S) ≤ R := by
  let f := score ν D b (translation s e) 0
  let Z := fun v => ∫ w, f (w+v) ∂stdGaussian (Space D)
  let Y := fun i => Z (masked D b S i)
  let g := fun i => if 0 ≤ Y i then (1:ℝ) else -1
  have hg (i) : |g i| ≤ 1 := by unfold g; split <;> simp
  have he (i) : |Y i| = Y i * g i := by
    unfold g
    split
    · rw [abs_of_nonneg (by assumption), mul_one]
    · rw [abs_of_neg (lt_of_not_ge (by assumption)), mul_neg_one]
  have hi := integral_state ν D (fun i => |Y i|)
  simp only [Y, masked, signal_read] at hi
  refine hi.le.trans ?_
  change ∑ i, prior ν D i * |Y i| ≤ R
  simp only [he]
  exact (le_abs_self _).trans (hb g hg)

/-- The first component of the orthogonal split is a linear map. -/
def projector (π : ↥D → κ) : Space D →ₗ[ℝ] low π where
  toFun := Local.retained (lowSplit π)
  map_add' := Local.retained_add _
  map_smul' c x := by simp [Local.retained, Gaussian.split]

theorem shift_moment (hP : Edge.Partition ν π b s ρ L d e)
    (hc : Edge.RowControl ν C) {h : Site} (hh : h = Pi.single e 1 ∨ h = -(Pi.single e 1))
    (hK : 0 < K)
    (hk : 4 * (Fintype.card κ:ℝ) * (36 * C * (L:ℝ)^2 * d / ρ^3) ≤ K) :
    (∑ i, prior ν D i * Real.exp (s^2 * ‖projector π (shifted D b h i) -
      projector π (signal D b i)‖^2 / K)) ≤ Real.sqrt 2 := by
  simp only [← map_sub]
  have he (x : Space D) : ‖projector π x‖ = ‖block π x‖ := retained_norm π _
  simpa only [he] using hP.shift_square hc hh hK hk

theorem lattice_low (hP : Edge.Partition ν π b s ρ L d e)
    (hc : Edge.RowControl ν C) (hk1 : 1 ≤ K) (hh : 1 ≤ H)
    (hK : 4 * (Fintype.card κ:ℝ) ≤ K)
    (hk : 4 * (Fintype.card κ:ℝ) * (36 * C * (L:ℝ)^2 * d / ρ^3) ≤ K)
    (hA : Input (prior ν D) (exterior (lowSplit π) (signal D b))
      (interiorSignal (lowSplit π) (signal D b)) t A J)
    (hU : Input (prior ν D) (exterior (lowSplit π) (masked D b S))
      (interiorSignal (lowSplit π) (masked D b S)) t A J) :
    IntegralBound (Local.reportLaw (prior ν D) (exterior (lowSplit π) (masked D b S)))
      (fun y => |Local.score (prior ν D) (exterior (lowSplit π) (signal D b))
        (exterior (lowSplit π) (direction D b (translation s e) 0)) y|) (lowCost s K H A) := by
  have hn := Amplified.noise_square π K hK
  have hp := zero_lt_one.trans_le hk1
  have ht := low_bound (prior_nonneg ν D) (prior_total ν D) hP.scale hk1 hh
    (S := projector π ∘ signal D b) (T := projector π ∘ shifted D b (Pi.single e 1))
    (R := projector π ∘ shifted D b (-(Pi.single e 1)))
    (U := projector π ∘ masked D b S) ⟨hn.1, hn.2⟩
    (shift_moment hP hc (Or.inl rfl) hp hk) (shift_moment hP hc (Or.inr rfl) hp hk)
    hU.positive hA.negative (plus_density ν D b (projector π) e)
    (minus_density ν D b (projector π) e)
  rw [← projected_direction D b (projector π) s e] at ht
  exact ht

theorem lattice_test_bound (hP : Edge.Partition ν π b s ρ L d e)
    (hc : Edge.RowControl ν C) (hk1 : 1 ≤ K) (hh : 1 ≤ H)
    (hK : 4 * (Fintype.card κ:ℝ) ≤ K)
    (hk : 4 * (Fintype.card κ:ℝ) * (36 * C * (L:ℝ)^2 * d / ρ^3) ≤ K)
    (hA : Input (prior ν D) (exterior (lowSplit π) (signal D b))
      (interiorSignal (lowSplit π) (signal D b)) t A J)
    (hU : Input (prior ν D) (exterior (lowSplit π) (masked D b S))
      (interiorSignal (lowSplit π) (masked D b S)) t A J)
    {M ε δ : ℝ} (he : 0 < ε) (hd : 0 ≤ δ) (hd' : δ ≤ 1) (ht : 8 * order ≤ t)
    (hs : L2Bound (Local.reportLaw (prior ν D) (masked D b S))
      (score ν D b (translation s e) 0) M) :
    TestBound (lowSplit π) (prior ν D) (signal D b) (direction D b (translation s e) 0)
      (masked D b S) (lowCost s K H A + ε*M^2 + ε⁻¹ * chiCost (ε^2) (excessCost δ t A J)
        (excessCost δ t A J)) := by
  have hl := lattice_low hP hc hk1 hh hK hk hA hU
  exact test_bound (lowSplit π) (prior_nonneg ν D) (prior_total ν D)
    he (sq_pos_of_pos he) hd hd' ht hA hU hs.integral_le hl

omit [Fintype κ] in
theorem size_of_test_bound {R : ℝ}
    (h : TestBound (lowSplit π) (prior ν D) (signal D b) (direction D b (translation s e) 0)
      (masked D b S) R) :
    size ν (meanScore ν D b (translation s e) 0 S) ≤ R := by
  apply size_of_reading
  intro g hg
  simpa only [testReading, integral_mul_const, reading] using
    h (fun _ => g) (fun _ => measurable_const) (fun _ => hg)

theorem lattice_bound (hP : Edge.Partition ν π b s ρ L d e)
    (hc : Edge.RowControl ν C) (hk1 : 1 ≤ K) (hh : 1 ≤ H)
    (hK : 4 * (Fintype.card κ:ℝ) ≤ K)
    (hk : 4 * (Fintype.card κ:ℝ) * (36 * C * (L:ℝ)^2 * d / ρ^3) ≤ K)
    (hA : Input (prior ν D) (exterior (lowSplit π) (signal D b))
      (interiorSignal (lowSplit π) (signal D b)) t A J)
    (hU : Input (prior ν D) (exterior (lowSplit π) (masked D b S))
      (interiorSignal (lowSplit π) (masked D b S)) t A J)
    {M ε δ : ℝ} (he : 0 < ε) (hd : 0 ≤ δ) (hd' : δ ≤ 1) (ht : 8 * order ≤ t)
    (hs : L2Bound (Local.reportLaw (prior ν D) (masked D b S))
      (score ν D b (translation s e) 0) M) :
    size ν (meanScore ν D b (translation s e) 0 S) ≤
      lowCost s K H A + ε*M^2 + ε⁻¹ * chiCost (ε^2) (excessCost δ t A J)
        (excessCost δ t A J) := by
  exact size_of_test_bound (lattice_test_bound hP hc hk1 hh hK hk hA hU he hd hd' ht hs)

end StressTensor.Affine.Translation
end
