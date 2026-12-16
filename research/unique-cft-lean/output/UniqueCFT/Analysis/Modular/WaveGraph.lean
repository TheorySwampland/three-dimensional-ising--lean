module

public import UniqueCFT.Analysis.Modular.ComplexCalculus
public import UniqueCFT.Analysis.Modular.Gaussian.Basic
public import UniqueCFT.Analysis.Modular.Invariant

/-! The Gaussian multipliers exchange the two Tomita graph components
under reflected complex time. A real shift of one unit corresponds to
multiplying by the modular ratio, expressed with bounded operators. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Complex ClosedSubmodule
open scoped ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (S : StandardSubspace E)

theorem wave_reflect (z : ℂ) (s : ℝ) :
    wave z (1 - s) = conj (wave (-conj z) s) := by
  have hlog : logRatio (1 - s) = -logRatio s := by
    rw [logRatio, logRatio, sub_sub_cancel, ← Real.log_inv, inv_div]
  simp only [wave, hlog, sub_sub_cancel, mul_comm (1 - s) s, Complex.ofReal_neg,
    neg_neg, Contour.phi, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
    map_sub, map_neg, map_pow, starRingEnd_self_apply]
  congr 2
  ring

theorem wave_shift (z : ℂ) (s : Axis) :
    (s.val : ℂ) * wave (z + 1) s.val = (1 - s.val : ℂ) * wave z s.val := by
  rcases s.property.1.eq_or_lt with h | h
  · simp [← h]
  rcases s.property.2.eq_or_lt with h' | h'
  · simp [h']
  have hu : Complex.exp (logRatio s.val) = (1 - s.val : ℂ) / s.val := by
    rw [← Complex.ofReal_exp, logRatio, Real.exp_log (div_pos (sub_pos.mpr h') h)]
    push_cast
    rfl
  have hp : (s.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.ne'
  unfold wave Contour.phi
  rw [show -(-(logRatio s.val : ℂ)) ^ 2 - (z + 1) * -(logRatio s.val : ℂ) =
      (-(-(logRatio s.val : ℂ)) ^ 2 - z * -(logRatio s.val : ℂ)) + logRatio s.val by ring,
    Complex.exp_add, hu]
  field_simp

/-- The scalar coordinate acts by the modular transform. -/
def axisId : C(Axis, ℂ) := ⟨fun s => s.val, Complex.continuous_ofReal.comp continuous_subtypeVal⟩

theorem lift_axisId : lift S axisId = transform S :=
  (lift_real S (g := id) continuousOn_id fun _ => rfl).trans
    (cfc_id ℝ _ (transform_selfAdjoint S))

theorem lift_shift (z : ℂ) :
    transform S * lift S (waveMap (z+1)) = (1 - transform S) * lift S (waveMap z) := by
  have he : axisId * waveMap (z+1) = (1 - axisId) * waveMap z := by
    exact ContinuousMap.ext (wave_shift z)
  simpa only [map_mul, map_sub, map_one, lift_axisId] using congrArg (lift S) he

theorem lift_commute (f : C(Axis, ℂ)) : Commute (lift S f) (transform S) := by
  rw [← lift_axisId S]
  exact (Commute.all f axisId).map (lift S)

private theorem lift_decomp {f : C(Axis, ℂ)} {u v : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v)
    (he : ∀ s : Axis, f s = (u s.val : ℂ) + I * (v s.val : ℂ)) :
    lift S f = cfc u (transform S) + I • cfc v (transform S) := by
  let a : C(Axis, ℂ) := ⟨fun s => u s.val, continuous_ofReal.comp (hu.comp continuous_subtypeVal)⟩
  let b : C(Axis, ℂ) := ⟨fun s => v s.val, continuous_ofReal.comp (hv.comp continuous_subtypeVal)⟩
  have h : f = a + I • b := ContinuousMap.ext he
  rw [h, map_add, map_smul, lift_real S hu.continuousOn (f := a) (fun _ => rfl),
    lift_real S hv.continuousOn (f := b) (fun _ => rfl)]

theorem flip_lift_wave (z : ℂ) (x : E) :
    flip S (lift S (waveMap z) x) = lift S (waveMap (-conj z)) (flip S x) := by
  let u (s : ℝ) := (wave z s).re
  let v (s : ℝ) := (wave z s).im
  have hc : Continuous (wave z) := continuous_wave.comp (continuous_const.prodMk continuous_id)
  have hu : Continuous u := continuous_re.comp hc
  have hv : Continuous v := continuous_im.comp hc
  have hd : lift S (waveMap z) = cfc u (transform S) + I • cfc v (transform S) :=
    lift_decomp S hu hv fun s => by rw [waveMap_apply, mul_comm I]; exact (re_add_im _).symm
  have hq : lift S (waveMap (-conj z)) = cfc u (transform S.symplComp) -
      I • cfc v (transform S.symplComp) := by
    have ht := transform_selfAdjoint S
    have ha : cfc (fun s : ℝ => 1 - s) (transform S) = transform S.symplComp := by
      change cfc (fun s => (1 : ℝ → ℝ) s - id s) (transform S) = _
      rw [cfc_sub (1 : ℝ → ℝ) id, cfc_one ℝ _ ht, cfc_id ℝ _ ht, transform_one_sub]
    rw [← ha, ← cfc_comp u _ _ ht hu.continuousOn, ← cfc_comp v _ _ ht hv.continuousOn,
      sub_eq_add_neg, ← smul_neg, ← cfc_neg]
    apply lift_decomp S (hu.comp (continuous_const.sub continuous_id))
      ((hv.comp (continuous_const.sub continuous_id)).neg)
    intro s
    simp only [waveMap_apply, Function.comp_apply, u, v, wave_reflect, Complex.conj_re,
      Complex.conj_im, neg_neg, Pi.sub_apply, id_eq, Pi.neg_apply]
    rw [mul_comm I, Complex.re_add_im]
  rw [hd, hq, add_apply, sub_apply, smul_apply, smul_apply, map_add, flip_I,
    intertwine_cfc (flip_transform S) hu, intertwine_cfc (flip_transform S) hv,
    neg_smul, sub_eq_add_neg]

/-- A fixed vector of the Tomita involution yields reflected graph
values at all complex parameters. -/
theorem wave_graph (z : ℂ) {x : E} (hx : x ∈ S.toClosedSubmodule) :
    Graph S (lift S (waveMap z) x) (lift S (waveMap (-conj z)) x) := by
  have he (w : ℂ) : flip S (lift S (waveMap w) x) =
      lift S (waveMap (-conj w)) x - transform S (lift S (waveMap (-conj w)) x) := by
    rw [flip_lift_wave, (Graph.fixed hx).equation, map_sub]
    exact congrArg (_ - ·) (DFunLike.congr_fun (lift_commute S (waveMap (-conj w))).eq x)
  rw [graph_iff]
  exact ⟨by simpa only [map_neg, starRingEnd_self_apply, neg_neg] using he (-conj z), he z⟩

end UniqueCFT.Modular
end
