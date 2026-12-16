module

public import UniqueCFT.Lattice.Loop.Retained
public import UniqueCFT.Selection.FiniteArm.Aperture

/-! An absolute error on the moving table suffices. The retained slope
is increasing with the table index, so a signed lower bound at each
fixed aperture controls the missing half of the absolute value. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open MeasureTheory Set Real Filter QFTModel.Ising3D Entropy.Sweep FiniteArm
open scoped Topology

variable {ν : CriticalState} {P : AngularProfile} {C δ A : ℝ} {t : ℕ → ℝ} {k : ℕ → ℕ}

theorem slopeGap_mean (ν : CriticalState) (hr : Reserve P.p C P.η) (i : ℕ) (u : ℝ) :
    (∫ s, slopeGap ν P.p C (P.scale i) (u+s) ∂timeMeasure P.α) =
      retainedReading ν P.α P.p C (P.scale i) u - pairReading ν P.α u := by
  have hi := (hr.retained (P.admissible i)).slope_weighted ν P.kernel u
  unfold retainedReading cutReading pairReading slopeGap
  rw [← timeMeasure.smooth P.kernel, ← timeMeasure.smooth P.kernel,
    integral_sub ((timeMeasure.integrable_iff P.kernel _).mpr hi)
      (pair_integrable ν P.kernel _)]

theorem slopeGap_mono (ν : CriticalState) (hr : Reserve P.p C P.η)
    {i n : ℕ} (hin : i ≤ n) (u : ℝ) :
    slopeGap ν P.p C (P.scale i) u ≤ slopeGap ν P.p C (P.scale n) u := by
  have h := cutSlope_mono ν (hr.retained (P.admissible i)) (hr.retained (P.admissible n))
    (c := 1) (fun r _ z => (one_mul _).le.trans (hr.antitone r z (P.admissible n)
      (P.admissible i) (P.antitone (Nat.cast_le.mpr hin)))) u
  rw [one_mul] at h
  exact sub_le_sub_right h _

theorem slopeError_compare (ν : CriticalState) (hr : Reserve P.p C P.η)
    {i n : ℕ} (hin : i ≤ n) (t : ℕ → ℝ) (j : ℕ) :
    slopeError ν P C t (i,j) ≤ 2 * slopeError ν P C t (n,j) -
      (retainedReading ν P.α P.p C (P.scale i) (t j) - pairReading ν P.α (t j)) := by
  have hi := slopeGap_integrable ν hr i (t j)
  have hn := (slopeGap_integrable ν hr n (t j)).abs.const_mul 2
  rw [← slopeGap_mean ν hr]
  unfold slopeError
  rw [← integral_const_mul, ← integral_sub hn hi]
  apply integral_mono hi.abs (hn.sub' hi)
  intro s
  have hu := slopeGap_mono ν hr hin (t j+s)
  have hv := le_abs_self (slopeGap ν P.p C (P.scale n) (t j+s))
  have hw := abs_nonneg (slopeGap ν P.p C (P.scale n) (t j+s))
  exact abs_le.mpr ⟨by linarith only [hw],by linarith only [hu,hv]⟩

theorem RetainedLimit.of_moving (hr : Reserve P.p C P.η) (hp : P.p ≤ 1/12)
    (hl : LateLower (fun ε u => retainedReading ν P.α P.p C ε u - pairReading ν P.α u)
      P.η A δ) (hd : 0 < δ) (ht : Tendsto t atTop atTop) (hk : Tendsto k atTop atTop)
    (hm : Tendsto (fun j => slopeError ν P C t (k j,j)) atTop (𝓝 0)) :
    RetainedLimit ν P C t := by
  have hi : Tendsto (Prod.fst : ℕ × ℕ → ℕ) iteratedTail atTop :=
    tendsto_fst.mono_left curry_le_prod
  have hs := ((P.small.mono_right nhdsWithin_le_nhds).rpow_const (p := δ) (Or.inr hd.le)).comp hi
  have hu := ((tendsto_snd_iterated.mpr hm).const_mul 2).add (hs.const_mul A)
  rw [zero_rpow hd.ne',mul_zero,mul_zero,add_zero] at hu
  refine ⟨hr,hp,squeeze_zero' (Eventually.of_forall fun _ =>
    integral_nonneg fun _ => abs_nonneg _) ?_ hu⟩
  apply eventually_curry_iff.mpr
  refine Eventually.of_forall fun i => ?_
  have he := P.admissible i
  filter_upwards [hk.eventually (eventually_ge_atTop i),
    ht.eventually (hl _ he.1)] with j hj hh
  apply (slopeError_compare ν hr hj t j).trans
  exact (sub_le_sub_left (hh _ ⟨le_rfl,he.2⟩) _).trans_eq (by rw [sub_neg_eq_add]; rfl)

end UniqueCFT.Selection.Loop
end
