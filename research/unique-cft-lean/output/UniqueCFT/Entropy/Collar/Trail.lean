module

public import UniqueCFT.Entropy.Collar.Inset
public import UniqueCFT.Entropy.Loop.Orbit
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The histories of the two contacts in the frame of the current
disk. The second history is the reflection of the first. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Set Real Metric Geometry
open scoped ComplexConjugate

def trail (i : Bool) (d r ψ : ℝ) : Set ℂ :=
  {v | ∃ θ ∈ Icc 0 ψ, dist (if i then v else conj v) (Geometry.Roll.center d θ) < r}

private theorem trail_iff (i : Bool) (d r ψ : ℝ) (v : ℂ) :
    v ∈ trail i d r ψ ↔ 0 ≤ ψ ∧
      ∃ t ∈ Icc (0:ℝ) 1, dist (if i then v else conj v) (Geometry.Roll.center d (ψ*t)) < r := by
  constructor
  · rintro ⟨θ,hθ,hv⟩
    have hp := hθ.1.trans hθ.2
    refine ⟨hp,?_⟩
    rcases hp.eq_or_lt with he|he
    · have h₀ := hθ.2.trans he.ge
      refine ⟨0,⟨le_rfl,zero_le_one⟩,?_⟩
      rwa [mul_zero,← h₀.antisymm hθ.1]
    exact ⟨θ/ψ,⟨div_nonneg hθ.1 he.le,(div_le_one he).mpr hθ.2⟩,
      by rwa [mul_div_cancel₀ _ he.ne']⟩
  rintro ⟨hp,t,ht,hv⟩
  exact ⟨ψ*t,⟨mul_nonneg hp ht.1,mul_le_of_le_one_right hp ht.2⟩,hv⟩

private theorem trail_graph (i : Bool) :
    MeasurableSet {q : ℝ × ℝ × ℝ × ℂ | q.2.2.2 ∈ trail i q.1 q.2.1 q.2.2.1} := by
  have he : {q : ℝ × ℝ × ℝ × ℂ | q.2.2.2 ∈ trail i q.1 q.2.1 q.2.2.1} =
      {q | 0 ≤ q.2.2.1} ∩ ⋃ t ∈ Icc (0:ℝ) 1,
        {q | dist (if i then q.2.2.2 else conj q.2.2.2)
          (Geometry.Roll.center q.1 (q.2.2.1*t)) < q.2.1} := by
    ext q
    simp only [mem_ofPred_eq,mem_inter_iff,mem_iUnion,exists_prop,trail_iff]
  rw [he]
  apply MeasurableSet.inter (measurableSet_le measurable_const (by fun_prop))
  apply IsOpen.measurableSet
  refine isOpen_iUnion fun t => isOpen_iUnion fun _ => isOpen_lt ?_ (by fun_prop)
  apply Continuous.dist
  · cases i
    · exact Complex.continuous_conj.comp continuous_snd.snd.snd
    exact continuous_snd.snd.snd
  have h : Continuous (fun q : ℝ × ℝ × ℝ × ℂ =>
      (-(q.1*sin (q.2.2.1*t)), q.1*(1-cos (q.2.2.1*t)))) := by fun_prop
  exact Complex.equivRealProdCLM.symm.continuous.comp h

theorem measurable_trail {X : Type*} [MeasurableSpace X] (i : Bool)
    {d r ψ : X → ℝ} {v : X → ℂ} (hd : Measurable d) (hr : Measurable r)
    (hψ : Measurable ψ) (hv : Measurable v) :
    MeasurableSet {x | v x ∈ trail i (d x) (r x) (ψ x)} :=
  (hd.prodMk (hr.prodMk (hψ.prodMk hv))) (trail_graph i)

theorem window_trail (i : Bool) (d r ψ : ℝ) : Window (trail i d r ψ) := by
  refine ⟨measurable_trail i measurable_const measurable_const measurable_const measurable_id',?_⟩
  refine isBounded_iff_forall_norm_le.mpr ⟨r+3*|d|,?_⟩
  rintro z ⟨θ,_,hz⟩
  have hb : ‖Geometry.Roll.center d θ‖ ≤ 3*|d| := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Geometry.Roll.center,abs_neg,abs_mul,abs_of_nonneg (sub_nonneg.mpr (cos_le_one θ))]
    linarith only [mul_le_of_le_one_right (abs_nonneg d) (abs_sin_le_one θ),
      mul_le_mul_of_nonneg_left (neg_one_le_cos θ) (abs_nonneg d)]
  have hh : dist (if i then z else conj z) 0 ≤ r + 3*|d| := (dist_triangle (if i then z else conj z) (Geometry.Roll.center d θ) 0).trans
    (add_le_add hz.le (by rw [dist_zero_right]; exact hb))
  rw [dist_zero_right] at hh
  cases i <;> simpa only [Bool.false_eq_true,ite_true,ite_false,Complex.norm_conj] using hh

variable {R b r s d ψ : ℝ} {z u v : ℂ} {i : Bool}

theorem trail_inset (hR : 0 < R) (hb : b ∈ Icc 0 (1/128))
    (hu : ‖u‖ = 1) (ha : 0 ≤ u.re) (hc : 0 < u.im)
    (hs : s ≤ R*u.im^2/64) (hr : R-s ≤ r) (hr' : r ≤ R) (hd : 3*r/2 ≤ d)
    (hx : r ≤ ‖v‖) (hv : v ∈ trail i d r ψ) (hψ : ψ ≤ π)
    (hz : dist z (u*v) ≤ s) : Collar.Chart.Inset R b u.im z := by
  obtain ⟨θ,hθ,ht⟩ := hv
  refine Collar.Chart.inset hR hb hu ha hc hs hr hr' hd hx ?_ hz
  exact ⟨if i then v else conj v,by split <;> simp,by split <;> simp,
    θ,⟨hθ.1,hθ.2.trans hψ⟩,ht⟩

end UniqueCFT.Entropy.Sweep.ArcLoop
end
