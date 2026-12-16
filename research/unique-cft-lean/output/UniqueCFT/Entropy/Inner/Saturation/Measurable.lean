module

public import UniqueCFT.Entropy.Contact.Basis
public import UniqueCFT.Entropy.Contact.Cut
public import UniqueCFT.Entropy.Inner.Saturation.Exhaustion
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! Measurability of a fixed two-probe reading as the radius varies.
A single sequence of factors in the right probe suffices for all radii.
Each factor gives a difference of monotone real functions on the open
set of valid radii. The full probe value may be infinite. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Saturation

open PulseWord.Algebra MeasureTheory Filter Set Metric
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}
    {a b r : ℝ} {L R : Set ℂ}

def valid (a b : ℝ) (L R : Set ℂ) : Set ℝ :=
  {r | 0 < r ∧ closure L ⊆ leftArm r (b*r) ∧ closure R ⊆ rightArm r (a*r)}

theorem valid_open (a b : ℝ) (L R : Set ℂ) : IsOpen (valid a b L R) :=
  isOpen_Ioi.inter ((leftArm_open L b).inter (rightArm_open R a))

theorem valid_apart (hm : PlanarLocal M) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : r ∈ valid a b L R) :
    Apart (M (ball 0 r)) (M L) ∧ Apart (M (ball 0 r)) (M R) ∧ Apart (M L) (M R) := by
  have hl := subset_closure.trans hr.2.1
  have ht := subset_closure.trans hr.2.2
  refine ⟨hm.locality (Set.disjoint_left.mpr fun _ hx hy => (hl hy).2 (ball_subset_closedBall hx)),
    hm.locality (Set.disjoint_left.mpr fun _ hx hy => (ht hy).2 (ball_subset_closedBall hx)),?_⟩
  exact hm.locality ((left_right_disjoint _ (mul_nonneg hb hr.1.le)
    (mul_nonneg ha hr.1.le)).mono hl ht)

theorem valid_matrix (hm : PlanarLocal M) (hl : IsOpen L) (ht : IsOpen R)
    (hr : r ∈ valid a b L R) :
    Approximable (M L) ∧ Approximable (M R) :=
  ⟨hm.matrix _ hl ((window_openWing _ _ _).bounded.subset (subset_closure.trans hr.2.1)),
    hm.matrix _ ht ((window_openWing _ _ _).bounded.subset (subset_closure.trans hr.2.2))⟩

def probeCharge (Ω : H) (M : Set ℂ → VonNeumannAlgebra H)
    (a b : ℝ) (L R : Set ℂ) : ℝ → ℝ≥0∞ :=
  (valid a b L R).indicator fun r =>
    chargeAt Ω (M (ball 0 r)) (join (M (ball 0 r)) (M L)) (M R)

private theorem test_measurable (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M)
    (ha : 0 ≤ a) (hb : 0 ≤ b) {X : VonNeumannAlgebra H} (hx : Factor X) (hx' : X ≤ M R) :
    Measurable (fun r : valid a b L R =>
      change Ω X (M (ball 0 r.val)) (join (M (ball 0 r.val)) (M L))) := by
  have hs : Monotone (fun r : valid a b L R => mutualInfo Ω X (M (ball 0 r.val))) := by
    intro r t hrt
    obtain ⟨_,h₁,_⟩ := valid_apart hm ha hb t.property
    exact hx.mutual_mono hΩ (hm.isotone (ball_subset_ball hrt)) (h₁.symm.mono hx' le_rfl)
  have ht : Monotone (fun r : valid a b L R =>
      mutualInfo Ω X (join (M (ball 0 r.val)) (M L))) := by
    intro r t hrt
    obtain ⟨_,h₁,h₂⟩ := valid_apart hm ha hb t.property
    exact hx.mutual_mono hΩ (join_mono (hm.isotone (ball_subset_ball hrt)) le_rfl)
      ((h₁.join_left h₂).symm.mono hx' le_rfl)
  exact (ht.measurable.sub hs.measurable).ennreal_ofReal

theorem measurable_probeCharge (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : IsOpen L) (ht : IsOpen R) :
    Measurable (probeCharge Ω M a b L R) := by
  apply measurable_of_restrict_of_restrict_compl (valid_open a b L R).measurableSet
  · rcases (valid a b L R).eq_empty_or_nonempty with he|⟨r,hr⟩
    · simp [probeCharge,he]
      exact measurable_const
    obtain ⟨hL,⟨X,hX⟩⟩ := valid_matrix hm hl ht hr
    apply measurable_of_tendsto_metrizable (fun n =>
      test_measurable (L := L) hΩ hm ha hb (hX.factor n) (hX.subset n))
    apply tendsto_pi_nhds.mpr
    intro t
    obtain ⟨h₁,h₂,h₃⟩ := valid_apart hm ha hb t.property
    rw [Set.domRestrict_apply,probeCharge,indicator_of_mem t.property]
    exact (hm.matrix _ isOpen_ball isBounded_ball).arm_tendsto hΩ hL hX h₁ h₂ h₃
  · have he : (valid a b L R)ᶜ.domRestrict (probeCharge Ω M a b L R) = fun _ => 0 :=
      funext fun t => by rw [Set.domRestrict_apply,probeCharge,indicator_of_notMem t.property]
    rw [he]
    exact measurable_const

theorem probeCharge_le (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (L R : Set ℂ) (r : ℝ) :
    probeCharge Ω M a b L R r ≤ cutContact Ω M r 0 (b*r) (a*r) := by
  by_cases hr : r ∈ valid a b L R
  · rw [probeCharge,indicator_of_mem hr,cutContact,diskAt_zero,leftAt_zero,rightAt_zero]
    have hl := subset_closure.trans hr.2.1
    have ht := subset_closure.trans hr.2.2
    have hd : Disjoint (ball 0 r) (rightArm r (a*r)) :=
      Set.disjoint_left.mpr fun _ hx hy => hy.2 (ball_subset_closedBall hx)
    have hap := (hm.locality hd).join_left (hm.locality
      (left_right_disjoint _ (mul_nonneg hb hr.1.le) (mul_nonneg ha hr.1.le)))
    apply chargeAt_le
    intro X hx hx'
    have hxR := hx'.trans (hm.isotone ht)
    refine le_trans ?_ (PulseWord.Algebra.change_le hx hxR Ω _ _)
    exact ENNReal.ofReal_le_ofReal (sub_le_sub
      (hx.mutual_mono hΩ (join_mono le_rfl (hm.isotone hl)) (hap.symm.mono hxR le_rfl)) le_rfl)
  · rw [probeCharge,indicator_of_notMem hr]
    exact bot_le

/-- A countable supremum suffices at every positive radius. -/
theorem cutContact_iSup (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M)
    (hc : CircleCover M r) (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) :
    cutContact Ω M r 0 (b*r) (a*r) =
      ⨆ i : ProbeIndex, ⨆ j : ProbeIndex, probeCharge Ω M a b (probeBase i) (probeBase j) r := by
  refine le_antisymm ?_ (iSup_le fun i => iSup_le fun j =>
    probeCharge_le hΩ hm ha.le hb.le _ _ r)
  have hl : IsOpen (leftArm r (b*r)) := (isOpen_tube _ _ _).sdiff isClosed_closedBall
  have ht : IsOpen (rightArm r (a*r)) := (isOpen_tube _ _ _).sdiff isClosed_closedBall
  have hbl := (window_openWing r (-(b*r)) 0).bounded
  have hbt := (window_openWing r 0 (a*r)).bounded
  obtain ⟨p,hp⟩ := exists_probe_exhaustion hl
  obtain ⟨q,hq⟩ := exists_probe_exhaustion ht
  have hdl : Disjoint (ball 0 r) (leftArm r (b*r)) :=
    Set.disjoint_left.mpr fun _ hx hy => hy.2 (ball_subset_closedBall hx)
  have hdt : Disjoint (ball 0 r) (rightArm r (a*r)) :=
    Set.disjoint_left.mpr fun _ hx hy => hy.2 (ball_subset_closedBall hx)
  rw [cutContact,diskAt_zero,leftAt_zero,rightAt_zero]
  apply charge_le_of_exhaustion hΩ (hm.matrix _ isOpen_ball isBounded_ball)
    (hm.matrix _ ht hbt)
    (fun i => hm.matrix _ (hp.open_set i) (hbl.subset (hp.subset i)))
    (fun j => hm.matrix _ (hq.open_set j) (hbt.subset (hq.subset j)))
    (fun i => hm.isotone (hp.subset i)) (fun j => hm.isotone (hq.subset j))
    (hp.adjoin hm.isotone hc hl hbl _ _) (hq.adjoin hm.isotone hc ht hbt _ _)
    (hm.locality hdl) ((hm.locality hdt).join_left
      (hm.locality (left_right_disjoint _ (mul_pos hb hr).le (mul_pos ha hr).le)))
  intro i j
  refine le_iSup_of_le (p i) (le_iSup_of_le (q j) ?_)
  rw [probeCharge,indicator_of_mem
    (show r ∈ valid a b (probeBase (p i)) (probeBase (q j)) from ⟨hr,hp.inside i,hq.inside j⟩)]

theorem measurable_cutContact (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M)
    (hc : ∀ r, 0 < r → CircleCover M r) (ha : 0 < a) (hb : 0 < b) :
    Measurable ((Ioi (0:ℝ)).indicator (fun r => cutContact Ω M r 0 (b*r) (a*r))) := by
  have he : (Ioi (0:ℝ)).indicator (fun r => cutContact Ω M r 0 (b*r) (a*r)) =
      fun r => ⨆ i : ProbeIndex, ⨆ j : ProbeIndex, probeCharge Ω M a b (probeBase i) (probeBase j) r := by
    funext r
    by_cases hr : 0 < r
    · rw [indicator_of_mem hr,cutContact_iSup hΩ hm (hc r hr) hr ha hb]
    rw [indicator_of_notMem hr]
    apply le_antisymm bot_le
    refine iSup_le fun i => iSup_le fun j => ?_
    rw [probeCharge,indicator_of_notMem
      (show r ∉ valid a b (probeBase i) (probeBase j) from fun hv => hr hv.1)]
    exact le_rfl
  rw [he]
  exact Measurable.iSup fun i => Measurable.iSup fun j =>
    measurable_probeCharge hΩ hm ha.le hb.le (isOpen_probeBase i) (isOpen_probeBase j)

theorem aemeasurable_cutContact (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M)
    (hc : ∀ r, 0 < r → CircleCover M r) (ha : 0 < a) (hb : 0 < b) :
    AEMeasurable (fun r => cutContact Ω M r 0 (b*r) (a*r))
      (volume.restrict (Ioi 0)) := by
  refine (measurable_cutContact hΩ hm hc ha hb).aemeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact indicator_of_mem hr _

end UniqueCFT.Entropy.Sweep.Inner.Saturation
end
