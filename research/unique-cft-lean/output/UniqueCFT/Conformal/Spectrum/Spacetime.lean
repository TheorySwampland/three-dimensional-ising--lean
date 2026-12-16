module

public import UniqueCFT.Conformal.Spectrum.Comparison
public import UniqueCFT.Conformal.Spectrum.Smoothing
import Mathlib.Tactic.Module

/-! If the two directions u+v and u−v are future directed then the
generator in direction v is defined on the full u-domain and has norm
at most that of the u-generator. This is a graph estimate, including
vectors outside the word domain. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum

open Diamond.Domain Complex Filter Set
open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open scoped Topology

variable {d : ℕ} [NeZero d] (R : WightmanFamily d) {a b u v : Point d}

theorem heat_factor_mem (hu : u ∈ closedFutureCone d) (ha : a ∈ closedFutureCone d)
    (hb : b ∈ closedFutureCone d) (he : a + b = (2 : ℝ) • u)
    {t : ℝ} (ht : 0 < t) (x : space R) :
    (heat R u hu).T t x ∈ (timeGroup R a).generatorDomain := by
  have hzero : (0 : Point d) ∈ closedFutureCone d := by
    simp [closedFutureCone, square_eq]
  have h := three_axes R a b 0 ha hb hzero u hu (h := 2) (by norm_num)
    (by rw [add_zero, he]) (z := vertical (t/2)) (by simpa using (half_pos ht).le) x
  have he' : ((2 : ℝ) : ℂ) * vertical (t/2) = vertical t := by
    unfold vertical
    push_cast
    ring
  rw [he', axis_vertical R u hu] at h
  rw [← h]
  exact (smooth_heat (positiveSpectrum R a ha) (half_pos ht) _).mem

theorem control_of_pair (hp : u + v ∈ closedFutureCone d) (hm : u - v ∈ closedFutureCone d)
    {x : space R} (hxp : x ∈ (timeGroup R (u + v)).generatorDomain)
    (hxm : x ∈ (timeGroup R (u - v)).generatorDomain) :
    x ∈ (timeGroup R v).generatorDomain ∧
      ‖energy (timeGroup R v) x‖ ≤ ‖energy (timeGroup R u) x‖ := by
  have hp' := smul_direction R hxp (1/2)
  have hs := add_direction R hp'.1 (smul_direction R hxm (1/2)).1
  have hd := add_direction R hp'.1 (smul_direction R hxm (-(1/2))).1
  rw [hp'.2, (smul_direction R hxm (1/2)).2,
    show (1/2 : ℝ) • (u + v) + (1/2 : ℝ) • (u - v) = u by module] at hs
  rw [hp'.2, (smul_direction R hxm (-(1/2))).2,
    show (1/2 : ℝ) • (u + v) + (-(1/2) : ℝ) • (u - v) = v by module] at hd
  refine ⟨hd.1, ?_⟩
  rw [hd.2, hs.2, neg_smul, ← sub_eq_add_neg, ← smul_sub, ← smul_add, norm_smul, norm_smul]
  exact mul_le_mul_of_nonneg_left (norm_energy_difference_le R hp hm hxp hxm) (norm_nonneg _)

theorem heat_control (hu : u ∈ closedFutureCone d)
    (hp : u + v ∈ closedFutureCone d) (hm : u - v ∈ closedFutureCone d)
    {t : ℝ} (ht : 0 < t) (x : space R) :
    (heat R u hu).T t x ∈ (timeGroup R v).generatorDomain ∧
      ‖energy (timeGroup R v) ((heat R u hu).T t x)‖ ≤
        ‖energy (timeGroup R u) ((heat R u hu).T t x)‖ :=
  control_of_pair R hp hm
    (heat_factor_mem R hu hp hm (by module) ht x)
    (heat_factor_mem R hu hm hp (by module) ht x)

/-- The real generator graph controls every displacement between the two
translated future cones. -/
theorem direction_control (hu : u ∈ closedFutureCone d)
    (hp : u + v ∈ closedFutureCone d) (hm : u - v ∈ closedFutureCone d)
    {x : space R} (hx : x ∈ (timeGroup R u).generatorDomain) :
    x ∈ (timeGroup R v).generatorDomain ∧
      ‖energy (timeGroup R v) x‖ ≤ ‖energy (timeGroup R u) x‖ := by
  let X := fun n : ℕ => (heat R u hu).T (width n) x
  let A := timeGroup R u
  let B := timeGroup R v
  have hw : Tendsto width atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall width_pos⟩
  have hX : Tendsto X atTop (𝓝 x) := (heat_tendsto R u hu x).comp hw
  have hA (n : ℕ) : X n ∈ A.generatorDomain ∧
      energy A (X n) = (heat R u hu).T (width n) (energy A x) :=
    (axis_preserves R u hu u (z := vertical (width n)) (by simpa using (width_pos n).le)
      ).preserves_energy hx
  have hB (n : ℕ) : X n ∈ B.generatorDomain ∧ ‖energy B (X n)‖ ≤ ‖energy A (X n)‖ :=
    heat_control R hu hp hm (width_pos n) x
  have hX' : Tendsto (fun n => energy A (X n)) atTop (𝓝 (energy A x)) :=
    ((heat_tendsto R u hu (energy A x)).comp hw).congr (fun n => (hA n).2.symm)
  have hc : CauchySeq (fun n => energy B (X n)) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hX'.cauchySeq ε hε
    refine ⟨N, fun n hn m hm' => ?_⟩
    have hsub {a b : Point d} (ha : a ∈ closedFutureCone d) (hb : b ∈ closedFutureCone d)
        (he : a + b = (2 : ℝ) • u) : X n - X m ∈ (timeGroup R a).generatorDomain := by
      have hi (j : ℕ) : X j ∈ (timeGroup R a).generatorDomain :=
        heat_factor_mem R hu ha hb he (width_pos j) x
      rw [← (timeGroup R a).generatorDomainSubmodule_carrier] at hi ⊢
      exact (timeGroup R a).generatorDomainSubmodule.sub_mem (hi n) (hi m)
    have h := (control_of_pair R hp hm (hsub hp hm (by module)) (hsub hm hp (by module))).2
    rw [energy_sub _ (hB n).1 (hB m).1, energy_sub _ (hA n).1 (hA m).1] at h
    rw [dist_eq_norm]
    exact h.trans_lt (by simpa only [dist_eq_norm] using hN n hn m hm')
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hc
  obtain ⟨hmem,he⟩ := closed_energy B (Eventually.of_forall fun n => (hB n).1) hX hy
  refine ⟨hmem, ?_⟩
  change ‖energy B x‖ ≤ _
  rw [he]
  exact le_of_tendsto_of_tendsto' hy.norm hX'.norm fun n => (hB n).2

theorem energy_heat_continuous (hu : u ∈ closedFutureCone d)
    (hp : u + v ∈ closedFutureCone d) (hm : u - v ∈ closedFutureCone d)
    {t : ℝ} (ht : 0 < t) :
    Continuous (fun x => energy (timeGroup R v) ((heat R u hu).T t x)) := by
  have hb (x : space R) := heat_control R hu hp hm ht x
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (g := fun y => ‖y-x‖ / t) (fun y => ?_) ?_
  · simp only [← energy_sub _ (hb y).1 (hb x).1, ← map_sub]
    exact (hb (y-x)).2.trans (heat_energy_bound (positiveSpectrum R u hu) ht (y-x))
  · simpa using ((tendsto_id.sub_const x).norm.div_const t :
      Tendsto (fun y => ‖y-x‖ / t) (𝓝 x) (𝓝 (‖x-x‖ / t)))

end UniqueCFT.GNS.Spectrum
end
