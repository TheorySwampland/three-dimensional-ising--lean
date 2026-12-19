module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Side.Identity
public import StressTensor.IsingIII.WardCharge.Observable.Local.Side.Charge
public import StressTensor.IsingIII.WardCharge.Observable.Local.Slab.Analytic
import StressTensor.IsingIII.WardCharge.Surface.Boundary

/-! The time jump for a separated Euclidean current. The analytic wall
is obtained from the regular Euclidean data themselves. Neither a
boundary growth rate nor a derivative estimate on an extra field is
needed. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Side

open Filter MeasureTheory QFTInfra.Foundation
open UniqueCFT.Diamond.Domain.Magnetic
open Plane (Place)
open Complex Metric
open scoped Topology SchwartzMap

variable {F : ℂ → ℂ} {R : ℝ} {J : Flux.Current} {η : 𝓢(Place, ℝ)}
    {m : ℕ} {x : Config 2 m}

/-- A fixed spatial plateau works for all sufficiently short time
windows. Moving the support of the latter inside the interval does not
alter the result. -/
theorem crossing_limit (i : Fin m) (hx : Function.Injective x) (hi : x i = 0)
    (hR : 0 < R) (hgap : ∀ j, j ≠ i → R ≤ |x j 0|)
    (hJ : Flux.regular (Set.range x) J)
    (hA : ∀ p ∉ Set.range x, ∀ k, AnalyticAt ℝ (fun u => J u k) p)
    (hη : HasCompactSupport ⇑η) (hη₀ : (η : Place → ℝ) =ᶠ[𝓝 0] fun _ => 1)
    (hf : DifferentiableOn ℂ F (offAxis R))
    (hface : ∀ t : ℝ, |t| < R → t ≠ 0 → F (t * I) = -I * Slab.face J η t) :
    ∃ r : ℝ, 0 < r ∧ ∀ h : ℝ → ℝ, Continuous h → HasCompactSupport h →
      (∀ t ∈ tsupport h, |t| < r) → (∫ t, h t) = 1 →
      Tendsto (crossing F h) (𝓝[>] 0) (𝓝 (Flux.slotCharge J x i)) := by
  have hp (p : Point 2) (h : p ∈ Set.range x) (hb : |p 0| < R) : p = 0 := by
    obtain ⟨j,rfl⟩ := h
    exact (congrArg x (by_contra fun hn => hb.not_ge (hgap j hn) : j = i)).trans hi
  obtain ⟨s,H,hs,hH,he⟩ := Slab.side_extension (J := J) (fun y hy => hA _ (by
    intro h
    have hz := hp (Plane.join 0 y) h (by simpa using hR)
    exact hy (by simpa only [Plane.foot_join,show Plane.foot 0 = 0 from rfl] using congrArg Plane.foot hz))) hη hη₀
  let r := min s R
  have hr := lt_min hs hR
  have hs' : r ≤ s := min_le_left _ _
  have hR' : r ≤ R := min_le_right _ _
  let G := fun q : ℂ => -H (q / I)
  have hg : DifferentiableOn ℂ G (ball 0 r) := by
    refine (hH.comp (differentiableOn_id.div_const I) ?_).neg
    intro z hz
    simpa [mem_ball_zero_iff,norm_div] using (mem_ball_zero_iff.mp hz).trans_le hs'
  have hside (t : ℝ) (ht : |t| < r) : G (t * I) = -Slab.side J η t := by
    rw [show G (t * I) = -H ((t:ℂ)*I/I) from rfl,mul_div_cancel_right₀ _ I_ne_zero,
      he t (ht.trans_le hs')]
  have hd := derivative_of_face (hf.mono (s := offAxis r)
    (fun _ hz => ⟨hz.1.trans_le hR',hz.2⟩))
    (fun t ht => hface t (ht.trans_le hR')) hJ
    (fun p h hb => congrFun (hp p h (hb.trans_le hR')) 0) hη hη₀ hg hside
  let a := r/2
  have ha : 0 < a := half_pos hr
  have hal : a < r := half_lt_self hr
  have hal' := hal.trans_le hR'
  have ho : IsOpen {p : Point 2 | |p 0| < a} :=
    isOpen_lt (continuous_apply _).abs continuous_const
  obtain ⟨χ,hχ,hsub,hχ₀⟩ := Surface.compact_plateau (K := {(0 : Point 2)})
    isCompact_singleton ho (Set.singleton_subset_iff.mpr (by simpa using ha))
  have hcut (j : Fin m) : (χ : Point 2 → ℝ) =ᶠ[𝓝 (x j)] fun _ => if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst j
      rw [hi]
      simpa only [ite_true] using hχ₀ 0 rfl
    simp only [ite_eq_right hij]
    exact notMem_tsupport_iff_eventuallyEq.mp fun hj =>
      (hal'.trans_le (hgap j (Ne.symm hij))).not_ge (le_of_lt (hsub hj))
  refine ⟨r,hr,?_⟩
  intro h hc hsup hw hu
  rw [Flux.slot_eq hJ hx i hχ hcut, Slab.charge_eq ha hJ
    (fun p h hb => hp p h (hb.trans_lt hal')) hη hη₀ hχ (hχ₀ 0 rfl) (fun _ h => hsub h)]
  have hj := (jump_of_extension ha hal hd hg (fun _ _ _ => rfl) hc hsup hw hu).2
  have hv : (∫ t : ℝ in -a..a, G (t * I)) = -(∫ t in -a..a, Slab.side J η t) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht => hside t ?_
    rw [Set.uIcc_of_le (neg_le_self ha.le)] at ht
    exact (abs_le.mpr ht).trans_lt hal
  rw [← ofReal_neg, hface (-a) (by rwa [abs_neg,abs_of_pos ha]) (neg_ne_zero.mpr ha.ne'),
    hface a (by rwa [abs_of_pos ha]) ha.ne', hv, sub_neg_eq_add, mul_sub, ← mul_assoc,
    ← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul, one_mul] at hj
  exact hj

end StressTensor.IsingIII.WardCharge.Observable.Local.Side
end
