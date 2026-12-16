module

public import UniqueCFT.Entropy.Loop.TorqueRow
public import UniqueCFT.Entropy.Loop.TorqueSelect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Beyond the pivot, all three conditioning regions are clipped at
the same height. The root has the prescribed graph abscissa and the
remaining half-disk is independent of the fitted slope. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Flux.Arm

open Set MeasureTheory Filter TwoSided

variable {S : Finset Site → ℝ} {M D q L y s : ℝ} {f : ℝ → ℝ}
    {U V W X : Set ℝ} {b : Arm}

structure Aligned (b : Arm) (f : ℝ → ℝ) : Prop where
  positive : 0 < b.start
  measurable : Measurable f
  bounded : locallyBounded f
  affine : ∀ x : ℝ, b.start < b.sign*x →
    f x = b.base + b.slope*(b.sign*x - b.start)

structure Applies (b : Arm) (U V : Set ℝ) : Prop where
  active : MeasurableSet U
  fixed : MeasurableSet V
  onArm : ∀ x : ℝ, b.start < b.sign*x → x ∈ U ∧ x ∉ V

theorem signed (b : Arm) (x : ℝ) : |b.sign*x| = |x| := by
  rw [abs_mul,b.abs_sign,one_mul]

theorem Aligned.factor_eq (h : Aligned b f) (hy : b.start < b.sign*y) :
    factor b.start y = b.sign*y - b.start := by
  unfold factor
  rw [←b.signed y,abs_of_pos (h.positive.trans hy),max_eq_left (sub_pos.mpr hy).le]

theorem Aligned.eq (h : Aligned b f) (hy : b.start < b.sign*y) (q : ℝ) :
    lift f b.start q y = b.base + b.slope*(b.sign*y-b.start) + q*(b.sign*y-b.start) := by
  rw [lift,h.affine y hy,h.factor_eq hy]

theorem Aligned.point_eq (h : Aligned b f) (hy : b.start < y) (q : ℝ) :
    Complex.mk (lift f b.start q (b.sign*y)) (b.sign*y) = b.point q (y-b.start) := by
  have he : b.sign*(b.sign*y) = y := by rw [←mul_assoc,b.sign_sq,one_mul]
  rw [h.eq (by rwa [he] : b.start < b.sign*(b.sign*y)) q,he,point,tip,
    sub_add_cancel,mul_comm q]

theorem Aligned.region (h : Aligned b f) (hu : Applies b U V)
    {w : ℂ} (hw : 0 < b.u w) (q L : ℝ) :
    w ∈ horizontal (lift f b.start q) U V ∩ window (b.start+L) ↔
      b.u w < L ∧ q*b.u w < b.v w := by
  have hy := sub_pos.mp hw
  obtain ⟨ha,hv⟩ := hu.onArm _ hy
  simp only [horizontal,window,mem_ofPred,mem_inter_iff,ha,hv,true_and,false_or,
    h.eq hy q,←b.signed w.im,abs_of_pos (h.positive.trans hy),u,v]
  constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith

theorem Aligned.straight (h : Aligned b f) (hu : Applies b U V)
    (hy : b.start < y) (hl : y ≤ b.start + L/2) (q : ℝ) :
    Straight (horizontal (lift f b.start q) U V ∩ window (b.start+L))
      (Complex.mk (lift f b.start q (b.sign*y)) (b.sign*y))
      ((b.slope+q)*b.sign) ((y-b.start)/2) := by
  intro w hw
  let z := Complex.mk (lift f b.start q (b.sign*y)) (b.sign*y)
  have he : b.sign*(b.sign*y) = y := by rw [←mul_assoc,b.sign_sq,one_mul]
  have hz : b.u z = y-b.start := by rw [u]; change b.sign*(b.sign*y)-_ = _; rw [he]
  have hh := abs_lt.mp ((b.along w z).trans_lt hw)
  rw [hz] at hh
  have hw' : 0 < b.u w := by linarith only [hy,hh.1]
  have hw'' : b.u w < L := by linarith only [hy,hl,hh.2]
  rw [h.region hu hw',and_iff_right hw'',h.eq (by rwa [he] : b.start < b.sign*(b.sign*y)) q,he]
  simp only [u,v]
  constructor <;> intro h' <;> linarith only [h',congrArg (fun t => b.slope*t) he,
    congrArg (fun t => q*t) he]

theorem Aligned.limit_cost (h : Aligned b f) (hu : Applies b U V)
    (hv : Applies b W X) (hs : Submodular S) (hm : SiteBound S M) (he : ExteriorDecay S)
    (hh : Step.HalfBound S D) (hk : 0 ≤ D) (hy : b.start < y) (hl : y ≤ b.start+L/2)
    (q : ℝ) :
    |tracer S f U V b.start q L (b.sign*y) - tracer S f W X b.start q L (b.sign*y)| ≤
      8*D*tailBound (y-b.start) := by
  have hp := half_pos (sub_pos.mpr hy)
  have hq := measurable_lift h.measurable b.start q
  exact ((_root_.abs_sub _ _).trans (add_le_add
    ((h.straight hu hy hl q).inside_bound hs hm he hh
      ((measurable_horizontal hq hu.active hu.fixed).inter (measurable_window _)) hp)
    ((h.straight hv hy hl q).inside_bound hs hm he hh
      ((measurable_horizontal hq hv.active hv.fixed).inter (measurable_window _)) hp))).trans
      (half_bound hk (sub_pos.mpr hy).le)

theorem Aligned.outer_cost (h : Aligned b f) (hu : Applies b U V)
    (hv : Applies b W X) (hs : Submodular S) (hm : SiteBound S M) (he : ExteriorDecay S)
    (hq : q ∈ Ioo 0 1) (hy : y ∈ Ioo b.start (b.start+L)) :
    |tracer S f U V b.start q L (b.sign*y) - tracer S f W X b.start q L (b.sign*y)| ≤
      b.test S L (b.point q (y-b.start)) := by
  let z := b.point q (y-b.start)
  have hz : z ∈ b.sector L := b.point_mem hq ⟨sub_pos.mpr hy.1,by linarith only [hy.2]⟩
  have hc : b.v z / b.u z = q := by
    rw [b.point_u,b.point_v,mul_div_cancel_left₀ _ (sub_pos.mpr hy.1).ne']
  have hq' := measurable_lift h.measurable b.start q
  have hd {R T : Set ℝ} (hT : Applies b R T) :=
    (measurable_horizontal hq' hT.active hT.fixed).inter (measurable_window (b.start+L))
  have bound {R T G H : Set ℝ} (hT : Applies b R T) (hH : Applies b G H) :=
    (b.chart.frame L).inside_pair hs hm he b.measurable_time (hd hT) (hd hH)
      (b.sandwiched hz (fun w hw hl ha => (h.region hT hw q L).mpr ⟨hl,by rwa [hc] at ha⟩)
        (fun w ha hw => by rw [hc]; exact (h.region hH hw q L).mp ha))
  unfold tracer readAt
  rw [h.point_eq hy.1]
  exact abs_sub_le_iff.mpr ⟨bound hu hv,bound hv hu⟩

end UniqueCFT.Entropy.Sweep.Flux.Arm
end
