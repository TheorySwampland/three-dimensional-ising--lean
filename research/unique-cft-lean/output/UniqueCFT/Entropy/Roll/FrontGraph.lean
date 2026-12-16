module

public import UniqueCFT.Entropy.Roll.Parametric

/-! Both the linear and circular families have measurable graphs.
Using a fractional path parameter avoids a countable choice of
endpoints depending on the observation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Roll.Parametric

open Set Metric Real Geometry.Roll

variable {X : Type*} [MeasurableSpace X] {d b : X → ℝ} {k : ℝ}

private theorem drift_graph (c : (ℝ × ℝ) × ℝ → ℂ) (hc : Continuous c) (k : ℝ) :
    MeasurableSet {q : ((ℝ × ℝ) × ℝ) × ℂ | q.2 ∈ drift (fun s => c (q.1.1,s)) k q.1.2} := by
  have he : {q : ((ℝ × ℝ) × ℝ) × ℂ | q.2 ∈ drift (fun s => c (q.1.1,s)) k q.1.2} =
      {q | 0 ≤ q.1.2} ∩ ⋃ t ∈ Icc (0:ℝ) 1,
      {q | dist q.2 (c (q.1.1,q.1.2*t)) < 1+k*(q.1.2*t)} := by
    ext q
    simp only [mem_ofPred_eq,mem_inter_iff,mem_iUnion,exists_prop]
    constructor
    · rintro ⟨s,hs,hz⟩
      have hp := hs.1.trans hs.2
      refine ⟨hp,?_⟩
      rcases hp.eq_or_lt with he|he
      · have ht := hs.1.antisymm (hs.2.trans he.ge)
        exact ⟨0,⟨le_rfl,zero_le_one⟩,by rwa [mul_zero,ht]⟩
      exact ⟨s/q.1.2,⟨div_nonneg hs.1 he.le,(div_le_one he).mpr hs.2⟩,
        by rwa [mul_div_cancel₀ _ he.ne']⟩
    rintro ⟨hp,t,ht,hz⟩
    exact ⟨q.1.2*t,⟨mul_nonneg hp ht.1,mul_le_of_le_one_right hp ht.2⟩,hz⟩
  rw [he]
  apply MeasurableSet.inter (measurableSet_le measurable_const (by fun_prop))
  exact (isOpen_iUnion fun t => isOpen_iUnion fun _ => isOpen_lt (by fun_prop) (by fun_prop)).measurableSet

theorem circular (hd : Measurable d) (hb : Measurable b) (hp : ∀ a, 0 < d a) (hk : k ≤ 1) :
    Parametric (fun a => front (d a) k (b a)) := by
  let c (q : (ℝ × ℝ) × ℝ) := Geometry.Roll.center q.1.1 (-(q.2*q.1.2))
  have hc : Continuous c := by
    have h : Continuous (fun q : (ℝ × ℝ) × ℝ =>
        (-(q.1.1*sin (-(q.2*q.1.2))),q.1.1*(1-cos (-(q.2*q.1.2))))) := by fun_prop
    exact Complex.equivRealProdCLM.symm.continuous.comp h
  refine ⟨fun a => (Front.window_frontSweep (hp a) hk _).sdiff (window_closedBall _ _),?_⟩
  let f (q : X × ℂ) := (((d q.1,(d q.1)⁻¹),b q.1),q.2)
  have hf : Measurable f := by unfold f; fun_prop
  have h := hf (drift_graph c hc k)
  simp only [front,frontSweep,div_eq_mul_inv]
  exact h.diff (measurable_snd measurableSet_closedBall)

theorem straight (hb : Measurable b) (hk : 0 ≤ k) :
    Parametric (fun a => linear k (b a)) := by
  refine ⟨fun a => ⟨(open_linear _ _).measurableSet,
    isBounded_ball.subset (linear_ball hk)⟩,?_⟩
  let f (q : X × ℂ) := ((((0:ℝ),(0:ℝ)),b q.1),q.2)
  have hf : Measurable f := by unfold f; fun_prop
  have h := hf (drift_graph (fun q => (q.2:ℂ)) (by fun_prop) (-k))
  simp only [linear,drift_linear]
  exact h.diff (measurable_snd measurableSet_closedBall)

end UniqueCFT.Entropy.Sweep.Roll.Parametric
end
