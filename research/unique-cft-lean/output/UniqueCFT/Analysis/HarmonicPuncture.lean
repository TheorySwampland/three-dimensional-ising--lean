module

public import UniqueCFT.Analysis.Maximum

/-! Bounded singularities at finitely many points do not affect the
three-dimensional maximum principle with a prescribed bound at infinity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTInfra.Foundation QFTModel.Ising3D.QuantumFieldTheory Filter Set Metric
open scoped Topology ContDiff

variable {ι : Type*} {x : Point 2} {u : Point 2 → ℝ}

private theorem laplacian3_sum_newton (v : ι → Point 2) (hx : ∀ i, x ≠ v i) (I : Finset ι) :
    ContDiffAt ℝ 2 (fun p => ∑ i ∈ I, 1 / radius (p - v i)) x ∧
      laplacian3 (fun p => ∑ i ∈ I, 1 / radius (p - v i)) x = 0 := by
  classical
  induction I using Finset.induction with
  | empty => simp [laplacian3, contDiffAt_const]
  | @insert i I hi ih =>
    have h := (contDiffAt_newton 1 (hx i)).of_le (m := 2) (by simp)
    simp only [Finset.sum_insert hi]
    exact ⟨h.add ih.1, (laplacian3_add h ih.1).trans
      (by rw [laplacian3_newton 1 (hx i), ih.2, add_zero])⟩

variable [Fintype ι]

/-- Comparison with a sum of positive fundamental solutions around the
punctures. The outer boundary uses the coordinate norm, the inner spheres
use the radius of the Euclidean metric. -/
private theorem compare_newton_barrier (v : ι → Point 2) {B r R ε : ℝ} (hB : 0 ≤ B)
    (hr : 0 < r) (hε : 0 < ε)
    (hreg : ∀ p, (∀ i, p ≠ v i) → ContDiffAt ℝ 2 u p ∧ 0 ≤ laplacian3 u p)
    (hb : ∀ p, (∀ i, p ≠ v i) → u p ≤ B)
    (houter : ∀ p, (∀ i, p ≠ v i) → R ≤ ‖p‖ → u p ≤ ε)
    (hx : ‖x‖ ≤ R) (hx' : ∀ i, r ≤ radius (x - v i)) :
    u x - B * r * (∑ i, 1 / radius (x - v i)) ≤ ε := by
  let V := fun p : Point 2 => ∑ i, 1 / radius (p - v i)
  let w := fun p => u p - B * r * V p
  let S := closedBall (0 : Point 2) R ∩ ⋂ i, {p | r ≤ radius (p - v i)}
  have hrcont (i : ι) : Continuous (fun p => radius (p - v i)) := by
    unfold radius
    fun_prop
  have hs : IsCompact S := (isCompact_closedBall _ _).inter_right
    (isClosed_iInter fun i => isClosed_le continuous_const (hrcont i))
  have hp {p} (hm : p ∈ S) (i : ι) : 0 < radius (p - v i) :=
    hr.trans_le (mem_iInter.mp hm.2 i)
  have hn {p} (hm : p ∈ S) : ∀ i, p ≠ v i := by
    intro i h
    have hpos := hp hm i
    simp [h, radius] at hpos
  have hw (p) (hm : p ∈ S) : ContDiffAt ℝ 2 w p ∧ 0 ≤ laplacian3 w p := by
    obtain ⟨hu, hlu⟩ := hreg p (hn hm)
    obtain ⟨hv, hlv⟩ := laplacian3_sum_newton v (hn hm) Finset.univ
    have hbc := (contDiffAt_const (c := B * r)).mul hv
    refine ⟨hu.sub hbc, ?_⟩
    unfold w V
    rw [laplacian3_sub hu hbc, laplacian3_const_mul _ hv, hlv, mul_zero, sub_zero]
    exact hlu
  refine maximum_principle3 (u := w) hs (fun p hm => (hw p hm).1.continuousAt.continuousWithinAt)
    (fun p hm => hw p (interior_subset hm)) ?_ ⟨?_, mem_iInter.mpr hx'⟩
  · intro p hm hbd
    have hnn (i : ι) (_ : i ∈ (Finset.univ : Finset ι)) :
        0 ≤ 1 / radius (p - v i) := (one_div_pos.mpr (hp hm i)).le
    by_cases ho : R ≤ ‖p‖
    · exact le_trans (sub_le_self _ (mul_nonneg (mul_nonneg hB hr.le) (Finset.sum_nonneg hnn)))
        (houter p (hn hm) ho)
    have he : ∃ i, radius (p - v i) ≤ r := by
      by_contra! he
      apply hbd
      apply mem_interior_iff_mem_nhds.mpr
      have h₁ := continuous_norm.continuousAt.eventually_lt continuousAt_const (lt_of_not_ge ho)
      have h₂ : ∀ᶠ q in 𝓝 p, ∀ i, r < radius (q - v i) :=
        eventually_all.mpr fun i => continuousAt_const.eventually_lt
          (hrcont i).continuousAt (he i)
      filter_upwards [h₁, h₂] with q hq hq'
      exact ⟨by simpa [mem_closedBall] using hq.le, mem_iInter.mpr fun i => (hq' i).le⟩
    obtain ⟨i, hi⟩ := he
    have heq : radius (p - v i) = r := le_antisymm hi (mem_iInter.mp hm.2 i)
    have hbp : B ≤ B * r * V p := calc
      B = B * r * (1 / radius (p - v i)) := by rw [heq]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.single_le_sum hnn (Finset.mem_univ i))
        (mul_nonneg hB hr.le)
    exact le_trans (sub_nonpos.mpr ((hb p (hn hm)).trans hbp)) hε.le
  · simpa [mem_closedBall] using hx

/-- A bounded-above subharmonic function off finitely many points, with
nonpositive upper limit at infinity, is nonpositive off those points. -/
theorem harmonic_le_zero_of_finite_punctures (v : ι → Point 2)
    (hreg : ∀ p, (∀ i, p ≠ v i) → ContDiffAt ℝ 2 u p ∧ 0 ≤ laplacian3 u p)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ p, (∀ i, p ≠ v i) → u p ≤ B)
    (hinf : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ p, (∀ i, p ≠ v i) → R ≤ ‖p‖ → u p ≤ ε)
    (hx : ∀ i, x ≠ v i) : u x ≤ 0 := by
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add]
  obtain ⟨R, houter⟩ := hinf ε hε
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i, r ≤ radius (x - v i) :=
    eventually_all.mpr fun i => (eventually_le_nhds (radius_sub_pos (hx i))).filter_mono
      nhdsWithin_le_nhds
  have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlim := (tendsto_const_nhds (x := u x)).sub
    ((ht.const_mul B).mul_const (∑ i, 1 / radius (x - v i)))
  simp only [mul_zero, zero_mul, sub_zero] at hlim
  apply le_of_tendsto hlim
  filter_upwards [eventually_mem_nhdsWithin, hsmall] with r hr hsmall'
  exact compare_newton_barrier v hB hr hε hreg hb
    (fun p hp h => houter p hp ((le_max_left _ ‖x‖).trans h)) (le_max_right R _) hsmall'

/-- A bounded harmonic function decaying at infinity vanishes off any
finite set of punctures. Its assigned values at the punctures do not matter. -/
theorem harmonic_zero_of_finite_punctures (v : ι → Point 2)
    (hreg : ∀ p, (∀ i, p ≠ v i) → ContDiffAt ℝ 2 u p ∧ laplacian3 u p = 0)
    {B : ℝ} (hb : ∀ p, (∀ i, p ≠ v i) → |u p| ≤ B)
    (hinf : Tendsto u (cocompact (Point 2)) (𝓝 0))
    (hx : ∀ i, x ≠ v i) : u x = 0 := by
  obtain ⟨c, hc, he⟩ : ∃ c : ℝ, |c| = 1 ∧ c * u x = |u x| := by
    rcases le_total 0 (u x) with h | h
    · exact ⟨1, abs_one, by rw [abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, by simp, by rw [abs_of_nonpos h, neg_one_mul]⟩
  apply abs_nonpos_iff.mp
  rw [← he]
  refine harmonic_le_zero_of_finite_punctures v (u := fun p => c * u p) ?_
    ((abs_nonneg _).trans (hb x hx)) ?_ ?_ hx
  · intro p hp
    obtain ⟨hd, hl⟩ := hreg p hp
    exact ⟨contDiffAt_const.mul hd, by rw [laplacian3_const_mul c hd, hl, mul_zero]⟩
  · intro p hp
    exact (le_abs_self _).trans (by rw [abs_mul, hc, one_mul]; exact hb p hp)
  · intro ε hε
    have ht := hinf.const_mul c
    rw [mul_zero, ← Metric.cobounded_eq_cocompact] at ht
    obtain ⟨R, _, hR⟩ := hasBasis_cobounded_norm.eventually_iff.mp
      (ht.eventually (eventually_le_nhds hε))
    exact ⟨R, fun p _ h => hR h⟩

end UniqueCFT
end
