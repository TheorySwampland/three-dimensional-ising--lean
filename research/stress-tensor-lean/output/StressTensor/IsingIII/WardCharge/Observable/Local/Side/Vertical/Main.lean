module

public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The extension of the derivative has a primitive on the whole disk.
The constants relating it to the two branches determine the smeared jump. -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.WardCharge.Observable.Local.Side

open Filter MeasureTheory Complex Metric Set
open scoped Topology Interval

variable {F G H P : ℂ → ℂ} {r a : ℝ}

/-- Compare the two primitives on one open half-disk. -/
private theorem side_constant
    (hd : ∀ z : ℂ, ‖z‖ < r → z.im ≠ 0 → HasDerivAt F (G z) z)
    (he : ∀ z : ℂ, ‖z‖ < r → z.im ≠ 0 → H z = G z)
    (hp : ∀ z ∈ ball (0 : ℂ) r, HasDerivAt P (H z) z)
    {s : Set ℂ} (ho : IsOpen s) (hv : Convex ℝ s) (hn : ∀ z ∈ s, z.im ≠ 0) :
    ∃ c : ℂ, EqOn F (fun z => P z + c) (ball (0 : ℂ) r ∩ s) := by
  have hf (z : ℂ) (hz : z ∈ ball (0 : ℂ) r ∩ s) : HasDerivAt F (H z) z := by
    have hz' := mem_ball_zero_iff.mp hz.1
    rw [he z hz' (hn z hz.2)]
    exact hd z hz' (hn z hz.2)
  exact (isOpen_ball.inter ho).exists_eq_add_of_deriv_eq
    ((convex_ball (0 : ℂ) r).inter hv).isPreconnected
    (fun z hz => (hf z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hp z hz.1).differentiableAt.differentiableWithinAt)
    (fun z hz => (hf z hz).deriv.trans (hp z hz.1).deriv.symm)

/-- Integrate the extension along the vertical diameter segment. Its value
at zero is irrelevant to the integral of the original derivative. -/
private theorem vertical_integral (ha : 0 < a) (har : a < r)
    (hh : DifferentiableOn ℂ H (ball 0 r))
    (he : ∀ z : ℂ, ‖z‖ < r → z.im ≠ 0 → H z = G z)
    (hp : ∀ z ∈ ball (0 : ℂ) r, HasDerivAt P (H z) z) :
    IntervalIntegrable (fun t : ℝ => G ((t : ℂ) * I)) volume (-a) a ∧
    (∫ t : ℝ in -a..a, G ((t : ℂ) * I)) =
      I * (P (-(a : ℂ) * I) - P ((a : ℂ) * I)) := by
  have hm (t : ℝ) (ht : t ∈ uIcc (-a) a) : (t : ℂ) * I ∈ ball (0 : ℂ) r := by
    rw [uIcc_of_le (neg_le_self ha.le)] at ht
    simpa [mem_ball_zero_iff, norm_mul] using lt_of_le_of_lt (abs_le.mpr ht) har
  have hi : IntervalIntegrable (fun t : ℝ => H ((t : ℂ) * I)) volume (-a) a :=
    (hh.continuousOn.comp (f := fun t : ℝ => (t : ℂ) * I)
      (by fun_prop) (fun t ht => hm t ht)).intervalIntegrable
  have hae : (fun t : ℝ => H ((t : ℂ) * I)) =ᵐ[volume.restrict (Ι (-a) a)]
      (fun t : ℝ => G ((t : ℂ) * I)) := by
    filter_upwards [Measure.ae_ne _ (0 : ℝ), ae_restrict_mem measurableSet_uIoc] with t hn ht
    exact he _ (mem_ball_zero_iff.mp (hm t (uIoc_subset_uIcc ht))) (by simpa using hn)
  refine ⟨hi.congr_ae hae, ?_⟩
  rw [← intervalIntegral.integral_congr_ae_restrict hae]
  have hd (t : ℝ) (ht : t ∈ uIcc (-a) a) :
      HasDerivAt (fun u : ℝ => -I * P ((u : ℂ) * I)) (H ((t : ℂ) * I)) t := by
    have hline : HasDerivAt (fun u : ℝ => (u : ℂ) * I) I t := by
      simpa using (ofRealCLM.hasDerivAt (x := t)).mul_const I
    have h := ((hp _ (hm t ht)).comp t hline).const_mul (-I)
    rw [mul_left_comm (-I), neg_mul, I_mul_I, neg_neg, mul_one] at h
    exact h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, ofReal_neg]
  ring

/-- A common compact support permits both branches to approach the real
axis inside the disk, where the primitive is continuous. -/
private theorem branch_limit {l u : ℂ}
    (hp : ∀ z ∈ ball (0 : ℂ) r, HasDerivAt P (H z) z)
    (hl : EqOn F (fun z => P z + l) (ball 0 r ∩ {z | z.im < 0}))
    (hu : EqOn F (fun z => P z + u) (ball 0 r ∩ {z | 0 < z.im}))
    {h : ℝ → ℝ} (hc : Continuous h) (hs : HasCompactSupport h)
    (hw : ∀ t ∈ tsupport h, |t| < r) (hm : (∫ t, h t) = 1) :
    Tendsto (fun ε : ℝ => ∫ t : ℝ, h t •
      (F ((t : ℂ) - ε * I) - F ((t : ℂ) + ε * I))) (𝓝[>] 0) (𝓝 (l - u)) := by
  let L (p : ℝ × ℝ) := (p.2 : ℂ) - p.1 * I
  let U (p : ℝ × ℝ) := (p.2 : ℂ) + p.1 * I
  have hL : Continuous L := by unfold L; fun_prop
  have hU : Continuous U := by unfold U; fun_prop
  have hsub : {(0 : ℝ)} ×ˢ tsupport h ⊆
      (L ⁻¹' ball 0 r) ∩ (U ⁻¹' ball 0 r) := by
    rintro ⟨s,t⟩ ⟨hs',ht⟩
    change s = 0 at hs'
    simpa [hs', L, U, mem_ball_zero_iff] using hw t ht
  obtain ⟨v,w,hv,_,h0,hw',hvw⟩ := generalized_tube_lemma isCompact_singleton hs.isCompact
    ((isOpen_ball.preimage hL).inter (isOpen_ball.preimage hU)) hsub
  have hv₀ : v ∈ 𝓝 (0 : ℝ) := hv.mem_nhds (h0 rfl)
  let J (s t : ℝ) := h t • (P (L (s,t)) + l - (P (U (s,t)) + u))
  have hz (s t : ℝ) (ht : t ∉ tsupport h) : J s t = 0 := by
    have hzero : h t = 0 := (notMem_tsupport_iff_eventuallyEq.mp ht).eq_of_nhds
    simp [J, hzero]
  have hJ : ContinuousOn J.uncurry (v ×ˢ univ) := by
    intro p hp'
    by_cases ht : p.2 ∈ tsupport h
    · have hmem := hvw (show p ∈ v ×ˢ w from ⟨hp'.1, hw' ht⟩)
      have h₁ := (hp (L p) hmem.1).continuousAt.comp hL.continuousAt
      have h₂ := (hp (U p) hmem.2).continuousAt.comp hU.continuousAt
      exact ((hc.comp continuous_snd).continuousAt.smul
        ((h₁.add continuousAt_const).sub (h₂.add continuousAt_const))).continuousWithinAt
    · have hzero : ContinuousAt (fun _ : ℝ × ℝ => (0 : ℂ)) p := continuousAt_const
      refine ContinuousAt.continuousWithinAt (hzero.congr_of_eventuallyEq ?_)
      have he := (isClosed_tsupport h).isOpen_compl.mem_nhds ht
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds he] with q hq
      exact hz _ _ hq
  have hlim := (continuousOn_integral_of_compact_support (μ := volume) (f := J)
    hs.isCompact hJ (fun s t _ => hz s t)).continuousAt hv₀
  have hbase : (∫ t, J 0 t) = l - u := by
    calc
      _ = ∫ t, h t • (l - u) := by simp [J, L, U]
      _ = l - u := by rw [integral_smul_const, hm, one_smul]
  rw [← hbase]
  refine (hlim.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hv₀] with s (hs' : 0 < s) hsv
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  by_cases ht : t ∈ tsupport h
  · have hmem := hvw (show (s,t) ∈ v ×ˢ w from ⟨hsv, hw' ht⟩)
    have h₁ := hl (show L (s,t) ∈ ball 0 r ∩ {z | z.im < 0} from
      ⟨hmem.1, by simp [L, hs']⟩)
    have h₂ := hu (show U (s,t) ∈ ball 0 r ∩ {z | 0 < z.im} from
      ⟨hmem.2, by simp [U, hs']⟩)
    change J s t = h t • (F (L (s,t)) - F (U (s,t)))
    rw [h₁, h₂]
  · have hzero : h t = 0 := (notMem_tsupport_iff_eventuallyEq.mp ht).eq_of_nhds
    simp [J, hzero]

/-- Recover the smeared boundary jump of a primitive from the derivative's
holomorphic extension and two values of the primitive on the imaginary axis. -/
theorem jump_of_extension (ha : 0 < a) (har : a < r)
    (hd : ∀ z : ℂ, ‖z‖ < r → z.im ≠ 0 → HasDerivAt F (G z) z)
    (hh : DifferentiableOn ℂ H (ball 0 r))
    (he : ∀ z : ℂ, ‖z‖ < r → z.im ≠ 0 → H z = G z)
    {h : ℝ → ℝ} (hc : Continuous h) (hs : HasCompactSupport h)
    (hw : ∀ t ∈ tsupport h, |t| < r) (hu : (∫ t, h t) = 1) :
    IntervalIntegrable (fun τ : ℝ => G ((τ : ℂ) * I)) volume (-a) a ∧
    Tendsto (fun ε : ℝ => I * ∫ t : ℝ, h t •
      (F ((t : ℂ) - ε * I) - F ((t : ℂ) + ε * I))) (𝓝[>] 0)
      (𝓝 (I * (F (-(a : ℂ) * I) - F ((a : ℂ) * I)) -
        ∫ τ : ℝ in -a..a, G ((τ : ℂ) * I))) := by
  obtain ⟨P,hp⟩ := hh.isExactOn_ball
  obtain ⟨l,hl⟩ := side_constant hd he hp (isOpen_lt continuous_im continuous_const)
    (convex_halfSpace_im_lt 0) (fun _ hz => ne_of_lt hz)
  obtain ⟨u,hu'⟩ := side_constant hd he hp (isOpen_lt continuous_const continuous_im)
    (convex_halfSpace_im_gt 0) (fun _ hz => ne_of_gt hz)
  obtain ⟨hi,hint⟩ := vertical_integral ha har hh he hp
  refine ⟨hi, ?_⟩
  have h₁ : -(a : ℂ) * I ∈ ball 0 r ∩ {z | z.im < 0} := by
    simp [abs_of_pos ha, ha, har]
  have h₂ : (a : ℂ) * I ∈ ball 0 r ∩ {z | 0 < z.im} := by
    simp [abs_of_pos ha, ha, har]
  rw [hint, hl h₁, hu' h₂, show I * (P (-(a : ℂ) * I) + l - (P ((a : ℂ) * I) + u)) -
    I * (P (-(a : ℂ) * I) - P ((a : ℂ) * I)) = I * (l - u) by ring]
  exact (branch_limit hp hl hu' hc hs hw hu).const_mul I

end StressTensor.IsingIII.WardCharge.Observable.Local.Side
end
