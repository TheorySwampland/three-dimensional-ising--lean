module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Continuity of linear coordinate changes on real Schwartz tests.
Near the identity, every radial weight is controlled along the entire
segment from the original point to its image. The derivative slots
are controlled in operator norm by multilinear composition. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Filter Set
open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem radial_weight (x y : V) (hy : ‖y‖ ≤ ‖x‖ / 2)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ‖x‖ ≤ 2 * ‖x + t • y‖ := by
  have ht' : ‖t • y‖ ≤ ‖x‖ / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hy
  have h := norm_sub_le (x + t • y) (t • y)
  rw [add_sub_cancel_right] at h
  linarith

private theorem move_derivative (f : SchwartzMap V ℝ) (k n : ℕ)
    (x y : V) {δ : ℝ} (hδ' : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hy : ‖y‖ ≤ δ * ‖x‖) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f (x + y) - iteratedFDeriv ℝ n f x‖ ≤
      2 ^ (k+1) * SchwartzMap.seminorm ℝ (k+1) (n+1) f * δ := by
  have hy' : ‖y‖ ≤ ‖x‖ / 2 := by
    apply hy.trans
    rw [div_eq_mul_one_div, mul_comm ‖x‖]
    exact mul_le_mul_of_nonneg_right hδ (norm_nonneg _)
  let D := iteratedFDeriv ℝ n (f : V → ℝ)
  let g := fun t : ℝ => ‖x‖ ^ k • D (x + t • y)
  have hd (t : ℝ) : HasDerivAt g (‖x‖ ^ k • fderiv ℝ D (x + t • y) y) t := by
    have hd' : DifferentiableAt ℝ D (x + t • y) :=
      (f.smooth (n + 1)).contDiffAt.differentiableAt_iteratedFDeriv (by exact_mod_cast n.lt_succ_self)
    have ht : HasDerivAt (fun s : ℝ => x + s • y) y t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const y).const_add x
    exact (hd'.hasFDerivAt.comp_hasDerivAt t ht).const_smul (‖x‖ ^ k)
  let C := 2 ^ (k+1) * SchwartzMap.seminorm ℝ (k+1) (n+1) f
  have hb (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖deriv g t‖ ≤ C * δ := by
    rw [(hd t).deriv, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ ‖x‖^k * (‖fderiv ℝ D (x + t • y)‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (by positivity)
      _ ≤ ‖x‖^k * (‖fderiv ℝ D (x + t • y)‖ * (δ * ‖x‖)) := by gcongr
      _ = ‖x‖^(k+1) * ‖iteratedFDeriv ℝ (n+1) f (x+t • y)‖ * δ := by
        rw [show ‖fderiv ℝ D (x+t • y)‖ = _ from norm_fderiv_iteratedFDeriv, pow_succ]
        ring
      _ ≤ (2 * ‖x+t • y‖)^(k+1) * ‖iteratedFDeriv ℝ (n+1) f (x+t • y)‖ * δ := by
        gcongr
        exact radial_weight x y hy' ht
      _ ≤ C * δ := by
        rw [mul_pow, mul_assoc (2 ^ (k+1))]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (SchwartzMap.le_seminorm ℝ _ _ f _) (by positivity)) hδ'
  have hm := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (hd t).differentiableAt) hb (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one)
  simpa only [g, D, C, one_smul, zero_smul, add_zero, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) k), sub_zero, norm_one, mul_one] using hm

private abbrev Forms (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (n : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin n => V) ℝ

private def slots (n : ℕ) (L : V →L[ℝ] V) : Forms V n →L[ℝ] Forms V n :=
  ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => L)

private theorem slots_id (n : ℕ) (A : Forms V n) : slots n (ContinuousLinearMap.id ℝ V) A = A := by
  ext x
  rfl

private theorem continuous_slots (n : ℕ) : Continuous (slots (V := V) n) := by
  let T := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin n => V) (fun _ : Fin n => V) ℝ
  exact T.cont.comp (continuous_pi fun _ => continuous_id)

private theorem slots_bound (n : ℕ) (L : V →L[ℝ] V) (A B : Forms V n) :
    ‖slots n L A - B‖ ≤ ‖slots n L‖ * ‖A - B‖ +
      ‖slots n L - slots n (ContinuousLinearMap.id ℝ V)‖ * ‖B‖ := by
  have he : slots n L A - B = slots n L (A - B) +
      (slots n L - slots n (ContinuousLinearMap.id ℝ V)) B := by
    rw [map_sub, sub_apply, slots_id]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.le_opNorm _ _)
    (ContinuousLinearMap.le_opNorm _ _))

private theorem seminorm_bound (f : SchwartzMap V ℝ) (k n : ℕ)
    (e : V ≃L[ℝ] V) (h : ‖e.toContinuousLinearMap - ContinuousLinearMap.id ℝ V‖ ≤ 1/2) :
    SchwartzMap.seminorm ℝ k n (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e f - f) ≤
      ‖slots n e.toContinuousLinearMap‖ *
        (2^(k+1) * SchwartzMap.seminorm ℝ (k+1) (n+1) f *
          ‖e.toContinuousLinearMap - ContinuousLinearMap.id ℝ V‖) +
      ‖slots n e.toContinuousLinearMap - slots n (ContinuousLinearMap.id ℝ V)‖ *
        SchwartzMap.seminorm ℝ k n f := by
  have h₁ := apply_nonneg (SchwartzMap.seminorm ℝ k n) f
  have h₂ := apply_nonneg (SchwartzMap.seminorm ℝ (k+1) (n+1)) f
  apply SchwartzMap.seminorm_le_bound _ _ _ _ (by positivity)
  intro x
  let L := e.toContinuousLinearMap
  let D := iteratedFDeriv ℝ n (f : V → ℝ)
  have he : iteratedFDeriv ℝ n
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e f - f : SchwartzMap V ℝ) x =
      slots n L (D (L x)) - D x := by
    let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e f
    change iteratedFDeriv ℝ n ((g : V → ℝ) - (f : V → ℝ)) x = _
    rw [iteratedFDeriv_sub_apply (g.smooth n).contDiffAt (f.smooth n).contDiffAt]
    exact congrArg (· - D x) (L.iteratedFDeriv_comp_right (x := x)
      (i := n) (f.smooth n) le_rfl)
  let δ := L - ContinuousLinearMap.id ℝ V
  have hmove := move_derivative f k n x (δ x) (norm_nonneg _) h (δ.le_opNorm x)
  have hx : x + δ x = L x := by simp [δ]
  rw [hx] at hmove
  rw [he]
  refine (mul_le_mul_of_nonneg_left (slots_bound n L (D (L x)) (D x))
    (pow_nonneg (norm_nonneg _) k)).trans ?_
  rw [mul_add, mul_left_comm _ ‖slots n L‖,
    mul_left_comm _ ‖slots n L - slots n (ContinuousLinearMap.id ℝ V)‖]
  exact add_le_add (mul_le_mul_of_nonneg_left hmove (norm_nonneg (slots n L)))
    (mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℝ k n f x)
      (norm_nonneg (slots n L - slots n (ContinuousLinearMap.id ℝ V))))

private theorem norm_difference {E ι : Type*} [NormedAddCommGroup E]
    {l : Filter ι} {f : ι → E} {x : E} (h : Tendsto f l (𝓝 x)) :
    Tendsto (fun i => ‖f i - x‖) l (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp h

/-- A continuous family of linear coordinate maps approaching the
identity acts continuously on every real Schwartz function. Operator
norm convergence of the inverses is not needed. -/
theorem tendsto_schwartz_comp {ι : Type*} {l : Filter ι} {e : ι → V ≃L[ℝ] V}
    (he : Tendsto (fun i => (e i).toContinuousLinearMap) l (𝓝 (ContinuousLinearMap.id ℝ V)))
    (f : SchwartzMap V ℝ) :
    Tendsto (fun i => SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (e i) f) l (𝓝 f) := by
  let I := ContinuousLinearMap.id ℝ V
  have hδ : Tendsto (fun i => ‖(e i).toContinuousLinearMap - I‖) l (𝓝 0) := by
    simpa only [I, sub_self, norm_zero] using (he.sub_const I).norm
  rw [(schwartz_withSeminorms ℝ V ℝ).tendsto_nhds]
  rintro ⟨k,n⟩ ε hε
  have ht := ((continuous_slots (V := V) n).tendsto I).comp he
  have hn : Continuous (fun T : Forms V n →L[ℝ] Forms V n => ‖T‖) :=
    @continuous_norm (Forms V n →L[ℝ] Forms V n) _
  have h₁ := ((hn.tendsto _).comp ht).mul (hδ.const_mul
    ((2:ℝ)^(k+1) * SchwartzMap.seminorm ℝ (k+1) (n+1) f))
  have h₂ := (norm_difference (E := Forms V n →L[ℝ] Forms V n) ht).mul_const
    (SchwartzMap.seminorm ℝ k n f)
  have h := h₁.add h₂
  simp only [Function.comp_def, zero_mul, mul_zero, add_zero] at h
  filter_upwards [hδ.eventually_le_const (by norm_num : (0:ℝ) < 1/2),
    h.eventually_lt_const hε] with i hi hv
  exact (seminorm_bound f k n (e i) hi).trans_lt hv

end UniqueCFT.GNS
end
