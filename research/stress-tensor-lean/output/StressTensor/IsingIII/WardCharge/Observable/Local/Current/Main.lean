module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Current.Basic
import UniqueCFT.Field.Spectrum.Cone
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-! A compact potential compares two time windows. The argument differentiates
only in the current variable. The second application allows the centre of the
first window to depend on the position of another field. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Current

open Filter MeasureTheory
open QFTInfra.Foundation (Point)
open scoped Topology SchwartzMap ContDiff

open QFTInfra.Foundation.Minkowski (Spacelike)
open Set

variable {C : Set (Point 2)} {h k : Time} {η θ : Space}

theorem window_compact (hh : HasCompactSupport ⇑h) (hη : HasCompactSupport ⇑η) :
    HasCompactSupport ⇑(window h η) := by
  let e := Fin.consEquivL ℝ (fun _ : Fin 3 => ℝ)
  refine HasCompactSupport.of_support_subset_isCompact
    ((hh.isCompact.prod hη.isCompact).image e.continuous) fun y hy => ?_
  refine ⟨e.symm y, ⟨subset_tsupport (⇑h) ?_, subset_tsupport (⇑η) ?_⟩, e.apply_symm_apply y⟩
  · change h (y 0) ≠ 0
    exact fun he => hy (by rw [window_apply, he, Complex.ofReal_zero, zero_mul])
  · change η (Fin.tail y) ≠ 0
    exact fun he => hy (by rw [window_apply, he, Complex.ofReal_zero, mul_zero])

/-- The cutoff can be dropped as a germ at every point in causal contact. -/
theorem window_near (hc : Covers C (tsupport ⇑h) η) {x y : Point 2}
    (hx : x ∈ C) (hy : ¬ Spacelike (y - x)) :
    ⇑(window h η) =ᶠ[𝓝 y] fun w => (h (w 0) : ℂ) := by
  by_cases ht : y 0 ∈ tsupport ⇑h
  · have htail : Continuous (fun w : Point 2 => Fin.tail w) :=
      continuous_pi fun i => continuous_apply i.succ
    filter_upwards [(htail.tendsto y).eventually (hc x hx y ht hy)] with w hw
    change η (Fin.tail w) = 1 at hw
    rw [window_apply, hw, Complex.ofReal_one, mul_one]
  · have ht' : Continuous (fun w : Point 2 => w 0) := continuous_apply 0
    filter_upwards [(ht'.tendsto y).eventually (notMem_tsupport_iff_eventuallyEq.mp ht)] with w hw
    change h (w 0) = 0 at hw
    rw [window_apply, hw, Complex.ofReal_zero, zero_mul]

private theorem causal_bound {x y : Point 2} {R : ℝ} (hx : ‖x‖ ≤ R)
    (hy : ¬ Spacelike (y - x)) : ‖y‖ ≤ |y 0| + (R + R) := by
  have hr := (norm_nonneg x).trans hx
  have hs : (∑ i : Fin 2, (y i.succ - x i.succ)^2) ≤ (y 0 - x 0)^2 := by
    rw [Spacelike, UniqueCFT.GNS.Spectrum.square_eq, not_lt] at hy
    simp only [Pi.sub_apply] at hy
    linarith only [hy]
  refine (pi_norm_le_iff_of_nonneg (add_nonneg (abs_nonneg _) (add_nonneg hr hr))).mpr ?_
  intro j
  cases j using Fin.cases with
  | zero => rw [Real.norm_eq_abs]; exact le_add_of_nonneg_right (add_nonneg hr hr)
  | succ j =>
    have hsq : (y j.succ - x j.succ)^2 ≤ (y 0 - x 0)^2 :=
      (Finset.single_le_sum (f := fun i : Fin 2 => (y i.succ - x i.succ)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans hs
    have hcoord (i : Fin 3) : |x i| ≤ R := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm _ _).trans hx
    rw [Real.norm_eq_abs]
    calc
      _ = |y j.succ - x j.succ + x j.succ| := by rw [sub_add_cancel]
      _ ≤ |y j.succ - x j.succ| + |x j.succ| := abs_add_le _ _
      _ ≤ |y 0 - x 0| + R := add_le_add (sq_le_sq.mp hsq) (hcoord _)
      _ ≤ |y 0| + (R + R) := by
        rw [sub_eq_add_neg]
        have ht := abs_add_le (y 0) (-(x 0))
        rw [abs_neg] at ht
        linarith only [ht, hcoord 0]

/-- A normalized time test has a smooth primitive with constant tails. -/
private structure Ramp (h : Time) where
  val : ℝ → ℝ
  smooth : ContDiff ℝ ∞ val
  slope : ∀ t, HasDerivAt val (h t) t
  R : ℝ
  pos : 0 < R
  left : ∀ t, t ≤ -R → val t = 0
  right : ∀ t, R ≤ t → val t = 1

private theorem exists_ramp (hc : HasCompactSupport ⇑h) (hm : (∫ t, h t) = 1) :
    Nonempty (Ramp h) := by
  obtain ⟨R, hr, hb⟩ := hc.isCompact.isBounded.exists_pos_norm_le
  have hu (x : ℝ) (hx : h x ≠ 0) : -R ≤ x ∧ x ≤ R := by
    have ha := hb x (subset_tsupport _ hx)
    rwa [Real.norm_eq_abs, abs_le] at ha
  let A := fun t : ℝ => ∫ u in -(R+1)..t, h u
  have hd (t : ℝ) : HasDerivAt A (h t) t :=
    intervalIntegral.integral_hasDerivAt_right (h.continuous.intervalIntegrable _ _)
      h.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuous.continuousAt
  have hs : ContDiff ℝ ∞ A := by
    refine contDiff_infty_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt, ?_⟩
    rw [show deriv A = ⇑h from funext fun t => (hd t).deriv]
    exact h.smooth'
  refine ⟨A, hs, hd, R+1, by linarith only [hr], ?_, ?_⟩
  · intro t ht
    have he : EqOn (⇑h) (fun _ => (0 : ℝ)) (uIcc (-(R+1)) t) := by
      rw [uIcc_of_ge ht]
      intro x hx
      by_contra hn
      linarith only [(hu x hn).1, hx.2]
    unfold A
    rw [intervalIntegral.integral_congr he]
    simp
  · intro t ht
    unfold A
    rw [intervalIntegral.integral_eq_integral_of_support_subset, hm]
    intro x hx
    exact ⟨by linarith only [(hu x hx).1], by linarith only [(hu x hx).2, ht]⟩

private theorem Ramp.shift (A : Ramp h) (x : ℝ) :
    HasDerivAt (fun t => A.val (x+t)) (h x) 0 := by
  simpa only [Function.comp_def, add_zero, mul_one] using
    (A.slope (x+0)).comp 0 ((hasDerivAt_id' (0 : ℝ)).const_add x)

section Comparison

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The two time coordinates advance together along the current time
axis. The factor, including the test at the other point, is held fixed. -/
private structure Frame (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  dir : Fin 3 → E
  causal : E → Prop
  f : E → ℂ
  y : E → Point 2
  s : E → ℝ
  t : E → ℝ
  hf : ContDiff ℝ ∞ f
  hy : ContDiff ℝ ∞ y
  hs : ContDiff ℝ ∞ s
  ht : ContDiff ℝ ∞ t
  move : ∀ z i (r : ℝ), f (z + r • dir i) = f z ∧
    s (z + r • dir i) = s z + (if i = 0 then r else 0) ∧
    t (z + r • dir i) = t z + (if i = 0 then r else 0)
  compact : ∀ b : Point 2 → ℝ, HasCompactSupport b →
    HasCompactSupport (fun z => f z * (b (y z) : ℂ))
  bound : ∃ R : ℝ, 0 < R ∧ ∀ z, causal z → z ∈ tsupport f →
    ‖y z‖ ≤ |t z| + R ∧ |s z - t z| ≤ R

private def pulse (F : Frame E) (A : Ramp h) (B : Ramp k) (z : E) : ℂ :=
  F.f z * ((A.val (F.s z) - B.val (F.t z) : ℝ) : ℂ)

private theorem pulse_deriv (F : Frame E) (A : Ramp h) (B : Ramp k) (z : E) (i : Fin 3) :
    lineDeriv ℝ (pulse F A B) z (F.dir i) =
      if i = 0 then F.f z * (h (F.s z) : ℂ) - F.f z * k (F.t z) else 0 := by
  have he : (fun r : ℝ => pulse F A B (z + r • F.dir i)) = fun r =>
      F.f z * ((A.val (F.s z + (if i = 0 then r else 0)) -
        B.val (F.t z + (if i = 0 then r else 0)) : ℝ) : ℂ) := by
    funext r
    obtain ⟨ha, hb, hc⟩ := F.move z i r
    rw [pulse, ha, hb, hc]
  rw [lineDeriv, he]
  by_cases hi : i = 0
  · simp only [hi, ite_true]
    have hd : HasDerivAt (fun r => F.f z *
        ((A.val (F.s z + r) - B.val (F.t z + r) : ℝ) : ℂ))
        (F.f z * ((h (F.s z) - k (F.t z) : ℝ) : ℂ)) 0 :=
      ((A.shift (F.s z)).sub (B.shift (F.t z))).ofReal_comp.const_mul (F.f z)
    rw [hd.deriv, Complex.ofReal_sub, mul_sub]
  · simp [hi]

/-- On the causal set the difference of primitives vanishes identically
at both ends of time. A single large spacetime cutoff thus suffices. -/
private theorem compact_pulse (F : Frame E) (A : Ramp h) (B : Ramp k) :
    ∃ p : 𝓢(E, ℂ), HasCompactSupport ⇑p ∧
      ∀ z, F.causal z → ⇑p =ᶠ[𝓝 z] pulse F A B := by
  obtain ⟨R, hr, hb⟩ := F.bound
  let L := A.R + B.R + R
  let M := L + R + 1
  have hm : 0 < M := by unfold M L; linarith only [A.pos, B.pos, hr]
  let b : ContDiffBump (0 : Point 2) := ⟨M, M+1, hm, lt_add_one _⟩
  let P := fun z => F.f z * (b (F.y z) : ℂ) * ((A.val (F.s z) - B.val (F.t z) : ℝ) : ℂ)
  have hp : HasCompactSupport P := (F.compact b b.hasCompactSupport).mul_right
    (f' := fun z => ((A.val (F.s z) - B.val (F.t z) : ℝ) : ℂ))
  have smooth : ContDiff ℝ ∞ P :=
    (F.hf.mul (Complex.ofRealCLM.contDiff.comp (b.contDiff.comp F.hy))).mul
      (Complex.ofRealCLM.contDiff.comp ((A.smooth.comp F.hs).sub (B.smooth.comp F.ht)))
  refine ⟨hp.toSchwartzMap smooth, hp, fun z hz => ?_⟩
  change P =ᶠ[𝓝 z] pulse F A B
  by_cases hf : z ∈ tsupport F.f
  · obtain ⟨hy, hd⟩ := hb z hz hf
    by_cases ht : |F.t z| ≤ L
    · have hball : F.y z ∈ Metric.ball 0 b.rIn := by
        rw [Metric.mem_ball, dist_zero_right]
        exact (hy.trans (add_le_add ht le_rfl)).trans_lt (lt_add_one _)
      filter_upwards [(F.hy.continuous.tendsto z).eventually
        (b.eventuallyEq_one_of_mem_ball hball)] with w hw
      change b (F.y w) = 1 at hw
      simp only [P, pulse, hw, Complex.ofReal_one, mul_one]
    · have he : ∀ᶠ w in 𝓝 z, A.val (F.s w) = B.val (F.t w) := by
        unfold L at ht
        obtain ⟨hd₁, hd₂⟩ := abs_le.mp hd
        by_cases ht' : 0 ≤ F.t z
        · rw [abs_of_nonneg ht'] at ht
          have hs : A.R < F.s z := by linarith only [ht, hd₁, B.pos]
          have hk : B.R < F.t z := by linarith only [ht, A.pos, hr]
          filter_upwards [(F.hs.continuous.tendsto z).eventually_const_lt hs,
            (F.ht.continuous.tendsto z).eventually_const_lt hk] with w h₁ h₂
          rw [A.right _ h₁.le, B.right _ h₂.le]
        · rw [abs_of_neg (not_le.mp ht')] at ht
          have hs : F.s z < -A.R := by linarith only [ht, hd₂, B.pos]
          have hk : F.t z < -B.R := by linarith only [ht, A.pos, hr]
          filter_upwards [(F.hs.continuous.tendsto z).eventually_lt_const hs,
            (F.ht.continuous.tendsto z).eventually_lt_const hk] with w h₁ h₂
          rw [A.left _ h₁.le, B.left _ h₂.le]
      filter_upwards [he] with w hw
      simp only [P, pulse, hw, sub_self, Complex.ofReal_zero, mul_zero]
  · filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hf] with w hw
    change F.f w = 0 at hw
    simp only [P, pulse, hw, zero_mul]

private theorem compare_windows (F : Frame E) (J : Fin 3 → 𝓢(E, ℂ) →ₗ[ℂ] ℂ)
    (hJ : ∀ p : 𝓢(E, ℂ), HasCompactSupport ⇑p →
      J 0 (LineDeriv.lineDerivOp (F.dir 0) p) =
        ∑ i : Fin 2, J i.succ (LineDeriv.lineDerivOp (F.dir i.succ) p))
    (hl : ∀ g : 𝓢(E, ℂ), HasCompactSupport ⇑g →
      (∀ z ∈ tsupport ⇑g, ¬ F.causal z) → ∀ i, J i g = 0)
    (hh : HasCompactSupport ⇑h) (mh : (∫ t, h t) = 1)
    (hk : HasCompactSupport ⇑k) (mk : (∫ t, k t) = 1)
    {u v : 𝓢(E, ℂ)} (hu : HasCompactSupport ⇑u) (hv : HasCompactSupport ⇑v)
    (he : ∀ z, F.causal z → ⇑u =ᶠ[𝓝 z] fun w => F.f w * h (F.s w))
    (he' : ∀ z, F.causal z → ⇑v =ᶠ[𝓝 z] fun w => F.f w * k (F.t w)) :
    J 0 u = J 0 v := by
  obtain ⟨A⟩ := exists_ramp hh mh
  obtain ⟨B⟩ := exists_ramp hk mk
  obtain ⟨p, hp, hnear⟩ := compact_pulse F A B
  let d := fun i => (LineDeriv.lineDerivOp (F.dir i) p : 𝓢(E, ℂ))
  have hd (i : Fin 3) : HasCompactSupport ⇑(d i) :=
    hp.isCompact.of_isClosed_subset (isClosed_tsupport _)
      (SchwartzMap.tsupport_lineDerivOp_subset _ _)
  have hzero (g : 𝓢(E, ℂ)) (hg : HasCompactSupport ⇑g)
      (hz : ∀ z, F.causal z → ⇑g =ᶠ[𝓝 z] 0) (i : Fin 3) : J i g = 0 :=
    hl g hg (fun z hgz hc => notMem_tsupport_iff_eventuallyEq.mpr (hz z hc) hgz) i
  have hjet (z : E) (hz : F.causal z) (i : Fin 3) :
      ∀ᶠ w in 𝓝 z, d i w =
        if i = 0 then F.f w * (h (F.s w) : ℂ) - F.f w * k (F.t w) else 0 := by
    filter_upwards [(hnear z hz).eventuallyEq_nhds] with w hw
    rw [show d i w = lineDeriv ℝ p w (F.dir i) from SchwartzMap.lineDerivOp_apply _ _ _,
      hw.lineDeriv_eq, pulse_deriv]
  have h0 : J 0 (u - v) = J 0 (d 0) := by
    rw [← sub_eq_zero, ← map_sub]
    refine hzero _ ((hu.sub hv).sub (hd 0)) ?_ 0
    intro z hz
    filter_upwards [he z hz, he' z hz, hjet z hz 0] with w hw hw' hw''
    change u w - v w - d 0 w = 0
    rw [hw, hw', hw'', ite_eq_left rfl, sub_self]
  rw [← sub_eq_zero, ← map_sub, h0, show J 0 (d 0) = ∑ i : Fin 2, J i.succ (d i.succ)
    from hJ p hp]
  refine Finset.sum_eq_zero fun i _ => hzero _ (hd i.succ) ?_ _
  intro z hz
  filter_upwards [hjet z hz i.succ] with w hw
  change d i.succ w = 0
  rw [hw, ite_eq_right (Fin.succ_ne_zero i)]

end Comparison

private theorem advance (z : Point 2) (i : Fin 3) (r : ℝ) :
    (z + r • (Pi.single i 1 : Point 2)) 0 = z 0 + (if i = 0 then r else 0) := by
  by_cases he : i = 0
  · subst i; simp
  · simp [he, Ne.symm he]

private def singleFrame (hC : IsCompact C) : Frame (Point 2) where
  dir i := Pi.single i 1
  causal y := ∃ x ∈ C, ¬ Spacelike (y - x)
  f _ := 1
  y := id
  s z := z 0
  t z := z 0
  hf := contDiff_const
  hy := contDiff_id
  hs := by fun_prop
  ht := by fun_prop
  move z i r := ⟨rfl, advance z i r, advance z i r⟩
  compact b hb := by
    refine HasCompactSupport.of_support_subset_isCompact hb.isCompact fun y hy => ?_
    exact subset_tsupport _ (show b y ≠ 0 from fun he => hy (by simp [he]))
  bound := by
    obtain ⟨R, hr, hb⟩ := hC.isBounded.exists_pos_norm_le
    refine ⟨R + R, add_pos hr hr, ?_⟩
    rintro y ⟨x,hx,hy⟩ _
    exact ⟨causal_bound (hb x hx) hy, by simpa using (add_pos hr hr).le⟩

/-- Any two admissible windows give the same local commutator charge. -/
theorem charge_eq {J : Functional} (hC : IsCompact C)
    (hJ : Conserved J) (hl : LocalOn J C)
    (hu : Admissible C h η) (hv : Admissible C k θ) :
    J 0 (window h η) = J 0 (window k θ) := by
  refine compare_windows (singleFrame hC) J hJ ?_ hu.time hu.mass hv.time hv.mass
    (window_compact hu.time hu.space) (window_compact hv.time hv.space) ?_ ?_
  · intro g hg hs i
    refine hl g hg ?_ i
    intro y hy x hx
    exact not_not.mp fun hn => hs y hy ⟨x,hx,hn⟩
  · rintro y ⟨x,hx,hy⟩
    simpa only [singleFrame, one_mul] using window_near hu.covers hx hy
  · rintro y ⟨x,hx,hy⟩
    simpa only [singleFrame, one_mul] using window_near hv.covers hx hy

abbrev Pair := Point 2 × Point 2
abbrev PairTest := 𝓢(Pair, ℂ)
abbrev JointFunctional := Fin 3 → PairTest →ₗ[ℂ] ℂ

/-- Only the second slot, occupied by the current, is differentiated. -/
abbrev slotPartial (i : Fin 3) (f : PairTest) : PairTest :=
  LineDeriv.lineDerivOp ((0, Pi.single i 1) : Pair) f

def JointConserved (J : JointFunctional) : Prop :=
  ∀ g : PairTest, HasCompactSupport ⇑g →
    J 0 (slotPartial 0 g) = ∑ i : Fin 2, J i.succ (slotPartial i.succ g)

def JointLocal (J : JointFunctional) : Prop :=
  ∀ g : PairTest, HasCompactSupport ⇑g →
    (∀ z ∈ tsupport ⇑g, Spacelike (z.2 - z.1)) → ∀ i, J i g = 0

def shear : Pair ≃L[ℝ] Pair :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun z := (z.1, z.2 - z.1)
      invFun z := (z.1, z.2 + z.1)
      left_inv := by intro z; simp
      right_inv := by intro z; simp
      map_add' := by
        intro p q
        exact Prod.ext rfl (add_sub_add_comm p.2 q.2 p.1 q.1)
      map_smul' := by
        intro t p
        exact Prod.ext rfl (smul_sub t p.2 p.1).symm }

def fixed (f : Test) (h : Time) (η : Space) : PairTest :=
  SCV.schwartzExternalProduct f (window h η)

/-- The shear preserves the Schwartz class even for a noncompact first test. -/
def relative (f : Test) (h : Time) (η : Space) : PairTest :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ shear (fixed f h η)

theorem fixed_apply (f : Test) (h : Time) (η : Space) (z : Pair) :
    fixed f h η z = f z.1 * window h η z.2 := rfl

theorem relative_apply (f : Test) (h : Time) (η : Space) (z : Pair) :
    relative f h η z = f z.1 * window h η (z.2 - z.1) := rfl

variable {f : Test}

private theorem product_compact (hf : HasCompactSupport ⇑f)
    {g : Point 2 → ℂ} (hg : HasCompactSupport g) :
    HasCompactSupport (fun z : Pair => f z.1 * g z.2) := by
  refine HasCompactSupport.of_support_subset_isCompact (hf.isCompact.prod hg.isCompact)
    (fun z hz => ?_)
  change f z.1 * g z.2 ≠ 0 at hz
  exact ⟨subset_tsupport _ (left_ne_zero_of_mul hz), subset_tsupport _ (right_ne_zero_of_mul hz)⟩

theorem fixed_compact (hf : HasCompactSupport ⇑f)
    (hh : HasCompactSupport ⇑h) (hη : HasCompactSupport ⇑η) :
    HasCompactSupport ⇑(fixed f h η) :=
  product_compact hf (window_compact hh hη)

theorem relative_compact (hf : HasCompactSupport ⇑f)
    (hh : HasCompactSupport ⇑h) (hη : HasCompactSupport ⇑η) :
    HasCompactSupport ⇑(relative f h η) := by
  refine HasCompactSupport.of_support_subset_isCompact
    ((fixed_compact hf hh hη).isCompact.image shear.symm.continuous) fun z hz => ?_
  exact ⟨shear z, subset_tsupport (⇑(fixed f h η)) hz, shear.symm_apply_apply z⟩

private def pairFrame (hf : HasCompactSupport ⇑f) : Frame Pair where
  dir i := (0, Pi.single i 1)
  causal z := ¬ Spacelike (z.2 - z.1)
  f z := f z.1
  y := Prod.snd
  s z := z.2 0 - z.1 0
  t z := z.2 0
  hf := f.smooth'.comp contDiff_fst
  hy := contDiff_snd
  hs := by fun_prop
  ht := by fun_prop
  move z i r := by
    refine ⟨?_, ?_, advance z.2 i r⟩
    · change f (z.1 + r • (0 : Point 2)) = f z.1
      rw [smul_zero, add_zero]
    · change (z.2 + r • (Pi.single i 1 : Point 2)) 0 - (z.1 + r • (0 : Point 2)) 0 = _
      rw [advance, smul_zero, add_zero, add_sub_right_comm]
  compact b hb := by
    refine product_compact hf (g := fun y => (b y : ℂ)) ?_
    refine HasCompactSupport.of_support_subset_isCompact hb.isCompact fun y hy => ?_
    exact subset_tsupport _ (show b y ≠ 0 from fun he => hy (by simp [he]))
  bound := by
    obtain ⟨R, hr, hb⟩ := hf.isCompact.isBounded.exists_pos_norm_le
    refine ⟨R + R, add_pos hr hr, ?_⟩
    intro z hz hs
    have hx : z.1 ∈ tsupport ⇑f := by
      by_contra hn
      have he : (fun w : Pair => f w.1) =ᶠ[𝓝 z] 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp hn).comp_tendsto (continuous_fst.tendsto z)
      exact notMem_tsupport_iff_eventuallyEq.mpr he hs
    refine ⟨causal_bound (hb _ hx) hz, ?_⟩
    rw [sub_right_comm, sub_self, zero_sub, abs_neg, ← Real.norm_eq_abs]
    exact ((norm_le_pi_norm _ _).trans (hb _ hx)).trans (le_add_of_nonneg_right hr.le)

/-- Replace a window relative to the local field by a fixed window on
its support. The conservation and locality tests may depend on both slots. -/
theorem relative_eq_fixed {J : JointFunctional}
    (hJ : JointConserved J) (hl : JointLocal J) (hf : HasCompactSupport ⇑f)
    (hu : Admissible {0} h η) (hv : Admissible (tsupport ⇑f) k θ) :
    J 0 (relative f h η) = J 0 (fixed f k θ) := by
  refine compare_windows (pairFrame hf) J hJ ?_ hu.time hu.mass hv.time hv.mass
    (relative_compact hf hu.time hu.space) (fixed_compact hf hv.time hv.space) ?_ ?_
  · intro g hg hs i
    exact hl g hg (fun z hz => not_not.mp (hs _ hz)) i
  · intro z hz
    have hw := window_near hu.covers (mem_singleton (0 : Point 2))
      (y := z.2 - z.1) (by rw [sub_zero]; exact hz)
    have hc : Continuous (fun w : Pair => w.2 - w.1) := continuous_snd.sub continuous_fst
    filter_upwards [(hc.tendsto z).eventually hw] with w he
    exact congrArg (fun a => f w.1 * a) he
  · intro z hz
    by_cases hx : z.1 ∈ tsupport ⇑f
    · have hw := window_near hv.covers hx (y := z.2) hz
      filter_upwards [(continuous_snd.tendsto z).eventually hw] with w he
      exact congrArg (fun a => f w.1 * a) he
    · filter_upwards [(continuous_fst.tendsto z).eventually
        (notMem_tsupport_iff_eventuallyEq.mp hx)] with w he
      change f w.1 = 0 at he
      change f w.1 * window k θ w.2 = f w.1 * k (w.2 0)
      rw [he, zero_mul, zero_mul]

end StressTensor.IsingIII.WardCharge.Observable.Local.Current
end
