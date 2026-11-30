module

public import NonzeroQFT.RegularityMoment
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! Equicontinuity of mollified fields along a basis of physical displacements. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter Metric Set OsterwalderSchraderAxiom
open scoped Topology NNReal

/-- Replacing one coordinate at a time stays inside a cube in the sup norm. -/
private theorem lipschitzOnWith_of_coordinate_changes {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} {r : ℝ} (hr : 0 < r) {K : ℝ≥0}
    (h : ∀ (i : ι) (u : ι → ℝ), ‖u‖ < r → ∀ t : ℝ, |t| < r →
      dist (F (Function.update u i t)) (F u) ≤ (K : ℝ) * |t - u i|) :
    LipschitzOnWith ((Fintype.card ι : ℝ≥0) * K) F (ball 0 r) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  let w (s : Finset ι) (i : ι) := if i ∈ s then v i else u i
  have hcoord (x : ι → ℝ) (hx : x ∈ ball 0 r) (i : ι) : ‖x i‖ < r :=
    (norm_le_pi_norm x i).trans_lt (mem_ball_zero_iff.mp hx)
  have hsmall (s : Finset ι) : ‖w s‖ < r := by
    apply (pi_norm_lt_iff hr).mpr
    intro i
    by_cases hi : i ∈ s <;> simp only [w, hi, ite_true, ite_false] <;> first | exact hcoord u hu i | exact hcoord v hv i
  have hdist (s : Finset ι) :
      dist (F (w s)) (F u) ≤ (s.card : ℝ) * (K * dist u v) := by
    induction s using Finset.induction_on with
    | empty => simp [w]
    | @insert i s hi ih =>
      have he : w (insert i s) = Function.update (w s) i (v i) := by
        funext j
        by_cases hji : j = i <;> simp [w, hji]
      have hs := h i (w s) (hsmall s) (v i) (by simpa only [Real.norm_eq_abs] using hcoord v hv i)
      rw [← he] at hs
      simp only [w, hi, ite_false] at hs
      have hdiff : |v i - u i| ≤ dist u v := by simpa [Real.dist_eq, dist_comm v u] using dist_le_pi_dist v u i
      calc
        _ ≤ dist (F (w (insert i s))) (F (w s)) + dist (F (w s)) (F u) := dist_triangle _ _ _
        _ ≤ K * dist u v + (s.card : ℝ) * (K * dist u v) :=
          add_le_add (hs.trans (mul_le_mul_of_nonneg_left hdiff K.2)) ih
        _ = _ := by rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]; ring
  have H := hdist Finset.univ
  simp only [w, Finset.mem_univ, ite_true, Finset.card_univ] at H
  rw [dist_comm (F u)]
  simpa only [NNReal.coe_mul, NNReal.coe_natCast, mul_assoc] using H

/-- Uniform moment estimates along a finite basis, which may contain common translations,
give a neighborhood with a uniform Lipschitz estimate in the physical configurations. -/
theorem exists_mollifiedMoment_lipschitzOnWith_of_basis {n : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (μ : FieldLaw) (x : Config 2 n) (E : (ι → ℝ) ≃L[ℝ] Config 2 n)
    (hdir : ∀ i : ι, ∃ η > (0 : ℝ), ∃ C : ℝ≥0, ∀ z : Config 2 n, dist z x ≤ η →
      ∀ {ε : ℝ} (he : 0 < ε), ε ≤ η → ∀ t : ℝ, |t| ≤ η →
      |mollifiedMoment μ (z + t • E (Pi.single i 1)) ε he - mollifiedMoment μ z ε he| ≤ C * |t|) :
    ∃ U : Set (Config 2 n), IsOpen U ∧ x ∈ U ∧ ∃ R > (0 : ℝ), ∃ K : ℝ≥0,
      ∀ {ε : ℝ} (he : 0 < ε), ε ≤ R → LipschitzOnWith K (fun y => mollifiedMoment μ y ε he) U := by
  choose η hη C H using hdir
  have hnear (i) : ∀ᶠ R : ℝ in 𝓝[>] 0, R ≤ η i :=
    ((eventually_lt_nhds (hη i)).filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le
  have hpos : ∀ᶠ R : ℝ in 𝓝[>] 0, 0 < R := self_mem_nhdsWithin
  obtain ⟨R, hR, hmin⟩ := (hpos.and (eventually_all.mpr hnear)).exists
  obtain ⟨s,hs,hmap⟩ := Metric.mem_nhds_iff.mp (E.continuous.continuousAt.preimage_mem_nhds
    (show ball (E 0) R ∈ 𝓝 (E 0) from ball_mem_nhds _ hR))
  let r := min s (R/2)
  have hr : 0 < r := lt_min hs (half_pos hR)
  let U := {y : Config 2 n | E.symm (y - x) ∈ ball 0 r}
  let A := (∑ i, C i)
  have hU : IsOpen U := isOpen_ball.preimage (E.symm.continuous.comp (continuous_id.sub continuous_const))
  refine ⟨U,hU,by simpa [U] using hr,R,hR,((Fintype.card ι : ℝ≥0) * A) * ‖E.symm.toContinuousLinearMap‖₊,
    fun hε hεR => ?_⟩
  let F (u : ι → ℝ) := mollifiedMoment μ (x + E u) _ hε
  have hF : LipschitzOnWith ((Fintype.card ι : ℝ≥0) * A) F (ball 0 r) := by
    apply lipschitzOnWith_of_coordinate_changes hr
    intro i u hu t ht
    have hdz : dist (x + E u) x ≤ η i := by
      have hd := hmap (show u ∈ ball 0 s from mem_ball_zero_iff.mpr (hu.trans_le (min_le_left _ _)))
      simpa using (show dist (E u) (E 0) ≤ η i from (mem_ball.mp hd).le.trans (hmin i))
    have hu' : |u i| < r := (norm_le_pi_norm u i).trans_lt hu
    have hdt : |t - u i| ≤ η i :=
      (abs_sub _ _).trans (by linarith [show r ≤ R / 2 from min_le_right _ _, hmin i])
    have heq : x + E (Function.update u i t) = (x + E u) + (t - u i) • E (Pi.single i 1) := by
      have hup : Function.update u i t = u + (t - u i) • Pi.single i 1 := by
        funext j
        by_cases hji : j = i <;> simp [hji, Pi.single_eq_of_ne]
      rw [hup, map_add, map_smul, add_assoc]
    change dist (mollifiedMoment μ (x + E _) _ hε) (mollifiedMoment μ (x + E u) _ hε) ≤ _
    rw [Real.dist_eq, heq]
    have hCi : C i ≤ A := Finset.single_le_sum (f := C) (fun _ _ => bot_le) (Finset.mem_univ i)
    exact (H i _ hdz hε (hεR.trans (hmin i)) _ hdt).trans
      (mul_le_mul_of_nonneg_right (show (C i : ℝ) ≤ A from hCi) (abs_nonneg _))
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy z hz
  have he (v : Config 2 n) : F (E.symm (v-x)) = mollifiedMoment μ v _ hε := by simp [F]
  rw [← he y, ← he z]
  calc
    _ ≤ _ := hF.dist_le_mul _ hy _ hz
    _ ≤ _ := by
      have he' := E.symm.toContinuousLinearMap.lipschitzWith.dist_le_mul (y-x) (z-x)
      rw [dist_sub_right] at he'
      change ((Fintype.card ι : ℝ) * (A : ℝ)) * _ ≤
        (((Fintype.card ι : ℝ) * (A : ℝ)) * ‖E.symm.toContinuousLinearMap‖) * dist y z
      rw [mul_assoc ((Fintype.card ι : ℝ) * (A : ℝ))]
      exact mul_le_mul_of_nonneg_left he' (mul_nonneg (Nat.cast_nonneg _) A.2)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
