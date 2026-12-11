module

public import NonGaussianQFT.Cutoff.Saturation
public import NonGaussianQFT.Energy.Form
public import NonGaussianQFT.Energy.Covariance

/-! Accumulated shares, their clipped sum, and the part of the correction
which remains on the prescribed sites after all layers have been used. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

open ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice

private theorem add_share {S T u : ℝ} (hu : 0 ≤ u) :
    min T S + min u (max 0 (T - S)) = min T (S + u) := by
  rcases le_total T S with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h), min_eq_right hu,
      add_zero, min_eq_left (h.trans (le_add_of_nonneg_right hu))]
  · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h), add_min, add_sub_cancel, min_comm]

/-- The shares telescope to the smaller of the total target and the available
mass. A layer which first crosses the target contributes only the shortfall. -/
theorem sum_share (b : ℕ → Profile) {T : ℝ} (hT : 0 ≤ T) (N : ℕ) (x : Site)
    (hb : ∀ j < N, 0 ≤ b j x) :
    (∑ j ∈ Finset.range N, share b T j x) = min T (∑ j ∈ Finset.range N, b j x) := by
  induction N with
  | zero => simp [min_eq_right hT]
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih (fun j hj => hb j (by omega))]
    exact add_share (hb N N.lt_succ_self)

theorem fill_apply (v : Profile) (b : ℕ → Profile) (T : ℝ) (N : ℕ) (x : Site) :
    fill v b T N x = T⁻¹ * (v x * ∑ j ∈ Finset.range N, share b T j x) := by
  simp [fill, Finsupp.coe_finsetSum, Finset.mul_sum]

theorem fill_eq_of_le_sum {v : Profile} {b : ℕ → Profile} {T : ℝ} {N : ℕ} {x : Site}
    (hT : 0 < T) (hb : ∀ j < N, 0 ≤ b j x)
    (h : T ≤ ∑ j ∈ Finset.range N, b j x) : fill v b T N x = v x := by
  rw [fill_apply, sum_share b hT.le N x hb, min_eq_left h, mul_comm (v x),
    ← mul_assoc, inv_mul_cancel₀ hT.ne', one_mul]

theorem fill_bounds {v : Profile} {b : ℕ → Profile} {T : ℝ} {N : ℕ} {x : Site}
    (hT : 0 < T) (hv : 0 ≤ v x) (hb : ∀ j < N, 0 ≤ b j x) :
    0 ≤ fill v b T N x ∧ fill v b T N x ≤ v x := by
  rw [fill_apply, sum_share b hT.le N x hb]
  constructor
  · exact mul_nonneg (inv_nonneg.mpr hT.le) (mul_nonneg hv (le_min hT.le
      (Finset.sum_nonneg fun j hj => hb j (Finset.mem_range.mp hj))))
  · rw [inv_mul_le_iff₀ hT, mul_comm T]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) hv

/-- The multiscale adjustment changes no zero of the original profile. The
last restriction removes the prescribed sites exactly. -/
theorem support_corrected_subset (v : Profile) (b : ℕ → Profile) (T : ℝ) (N : ℕ)
    (A : Finset Site) : (corrected v b T N A).support ⊆ v.support \ A := by
  intro x hx
  rw [corrected, Finsupp.support_filter, Finset.mem_filter] at hx
  refine Finset.mem_sdiff.mpr ⟨Finsupp.mem_support_iff.mpr ?_, hx.2⟩
  intro hz
  exact Finsupp.mem_support_iff.mp hx.1 (by simp [fill_apply, hz])

/-- The part of the correction lying on the prescribed sites which was not
already supplied by the multiscale fill. -/
def residual (v : Profile) (b : ℕ → Profile) (T : ℝ) (N : ℕ) (A : Finset Site) : Profile :=
  v - fill v b T N - corrected v b T N A

theorem residual_apply (v : Profile) (b : ℕ → Profile) (T : ℝ) (N : ℕ) (A : Finset Site)
    (x : Site) :
    residual v b T N A x = if x ∈ A then v x - fill v b T N x else 0 := by
  by_cases hx : x ∈ A <;> simp [residual, corrected, hx]

theorem mem_of_mem_support_residual {v : Profile} {b : ℕ → Profile} {T : ℝ} {N : ℕ}
    {A : Finset Site} {x : Site} (hx : x ∈ (residual v b T N A).support) :
    x ∈ A ∧ x ∈ v.support ∧ fill v b T N x ≠ v x := by
  rw [Finsupp.mem_support_iff, residual_apply] at hx
  by_cases ha : x ∈ A
  · rw [ite_eq_left ha] at hx
    exact ⟨ha, Finsupp.mem_support_iff.mpr (fun h => hx (by simp [fill_apply, h])),
      (sub_ne_zero.mp hx).symm⟩
  · exact (hx (ite_eq_right ha)).elim

/-- At unit scale each coordinate difference has squared length at most
four times the squared length of the original profile. -/
theorem cost_one_le_dot (u : Profile) : cost 1 u ≤ 13 * dot u u := by
  have hshift (z : Site) : dot (shift z u - u) (shift z u - u) ≤ 4 * dot u u := by
    have h := dot_nonneg (shift z u + u)
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, dot_shift] at h ⊢
    linarith only [h]
  have hgrad : gradientSq u ≤ 12 * dot u u := by
    calc
      _ ≤ ∑ _i : Fin 3, 4 * dot u u := Finset.sum_le_sum fun _ _ => hshift _
      _ = _ := by simp; ring
  simp only [cost, Nat.cast_one, one_pow, one_mul]
  linarith only [hgrad]

/-- A residual taking values in the unit interval costs at most a constant
per site, independent of the number or arrangement of the layers. -/
theorem exists_energy_le_card (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Profile, (∀ x, 0 ≤ u x ∧ u x ≤ 1) →
      energy ν u ≤ C * (u.support.card : ℝ) := by
  obtain ⟨K, hK, hk⟩ := ν.hasEnergyBound.upper
  have hp := ν.boxSusceptibility_pos 1
  refine ⟨K * 13 / boxSusceptibility ν 1, by positivity, fun u hu => ?_⟩
  have hdot : dot u u ≤ (u.support.card : ℝ) := by
    rw [dot_eq]
    calc
      _ ≤ ∑ _x ∈ u.support, (1 : ℝ) := Finset.sum_le_sum fun x _ =>
        (mul_le_of_le_one_right (hu x).1 (hu x).2).trans (hu x).2
      _ = _ := by simp
  refine (hk 1 zero_lt_one u).trans ?_
  rw [div_mul_eq_mul_div, mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((cost_one_le_dot u).trans (mul_le_mul_of_nonneg_left hdot (by norm_num))) hK.le) hp.le

/-- The energy of the entire correction is controlled by the fill energy and
the number of sites still requiring an exact correction. -/
theorem exists_correction_le_of_support (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : Profile) (b : ℕ → Profile) (T : ℝ) (N : ℕ)
      (A S : Finset Site), (∀ x, 0 ≤ v x ∧ v x ≤ 1) → (∀ j < N, ∀ x, 0 ≤ b j x) →
      0 < T → (residual v b T N A).support ⊆ S →
      energy ν (v - corrected v b T N A) ≤
        2 * energy ν (fill v b T N) + C * (S.card : ℝ) := by
  obtain ⟨K, hK, hk⟩ := exists_energy_le_card ν
  refine ⟨2 * K, by positivity, fun v b T N A S hv hb hT hs => ?_⟩
  let u := residual v b T N A
  have hu (x : Site) : 0 ≤ u x ∧ u x ≤ 1 := by
    unfold u
    rw [residual_apply]
    by_cases hx : x ∈ A
    · rw [ite_eq_left hx]
      obtain ⟨hl, hr⟩ := fill_bounds hT (hv x).1 (fun j hj => hb j hj x)
      exact ⟨sub_nonneg.mpr hr, (sub_le_self _ hl).trans (hv x).2⟩
    · simp [hx]
  have hE : energy ν u ≤ K * (S.card : ℝ) := (hk u hu).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card hs)) hK.le)
  have he : v - corrected v b T N A = fill v b T N + u := by unfold u residual; abel
  rw [he]
  linarith only [ν.hasEnergyBound.parallelogram (fill v b T N) u,
    energy_nonneg ν (fill v b T N - u), hE]

/-- The remaining correction lies entirely on the last selected set.
Indeed a sufficient final score would have saturated the fill. -/
theorem support_residual_subset_selected (ν : CriticalState) {d t N n : ℕ} {α : ℝ}
    (hd : 2 ≤ d) (ht : 0 < t) (hn : 0 < n) (hnN : n ≤ N) (hα : 0 < α)
    (a : Site) (A : Finset Site) :
    (residual (shift a (tent (rad d t N 0))) (layer ν d t N n α a A) (α * (n : ℝ)) N A).support ⊆
      selected ν d t N n α a A N := by
  intro x hx
  obtain ⟨ha, hv, hne⟩ := mem_of_mem_support_residual hx
  have hbox : x ∈ Grid.translate a (box (rad d t N 0)) := by
    apply Grid.mem_translate.mpr
    apply support_tent_subset
    simpa only [Finsupp.mem_support_iff, shift_apply] using hv
  have hp : x ∈ patch a (rad d t N 0) := by
    apply Grid.mem_translate.mpr
    apply mem_box_iff_latticeRadius_le.mpr
    exact (mem_box_iff_latticeRadius_le.mp (Grid.mem_translate.mp hbox)).trans
      (Nat.le_add_right _ _)
  refine Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨ha, hp⟩, Or.inr ?_⟩
  by_contra! hscore
  have hlow := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hnN) hα.le).trans hscore
  exact hne (fill_eq_of_le_sum (by positivity) (fun _ _ => layer_nonneg _ _ _ _ _ _ _ _ _ _)
    (saturation ν hd ht hnN hα hbox hlow))

/-- The energy paid to remove the prescribed sites is at most twice the
energy of the fill plus a fixed cost per site of the last selected set. -/
theorem exists_energy_residual_le (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ d t N n : ℕ, 2 ≤ d → 0 < t → 0 < n → n ≤ N →
      ∀ α : ℝ, 0 < α → ∀ (a : Site) (A : Finset Site),
        let v := shift a (tent (rad d t N 0))
        let b := layer ν d t N n α a A
        let T := α * (n : ℝ)
        energy ν (v - corrected v b T N A) ≤
          2 * energy ν (fill v b T N) + C * ((selected ν d t N n α a A N).card : ℝ) := by
  obtain ⟨C, hC, hc⟩ := exists_correction_le_of_support ν
  refine ⟨C, hC, ?_⟩
  intro d t N n hd ht hn hnN α hα a A v b T
  apply hc v b T N A _
  · intro x
    unfold v
    rw [shift_apply]
    exact ⟨tent_nonneg _ _, tent_le_one _ _⟩
  · exact fun _ _ _ => layer_nonneg _ _ _ _ _ _ _ _ _ _
  · unfold T
    positivity
  · exact support_residual_subset_selected ν hd ht hn hnN hα a A

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus
end
