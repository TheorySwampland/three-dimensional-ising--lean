module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Order.Local
public import StressTensor.IsingIII.OPE.Buffered.Tube.Order.Swap
import Mathlib.Tactic.NormNum

/-! A spacelike contact gives an open patch of the swapped chamber on
which the continued scalar branch agrees with the swapped tube value.
The exterior configuration is allowed to vary throughout the patch. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTInfra.Foundation.Tube StressTensor.IsingIII.WardCharge.Observable.Local
open scoped Topology

variable {n : ℕ} {H Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : JointField 2 H Λ} {W : JointDistribution 2 Λ}

#check @insertComplex_mem
#check @insertComplex_add_real_iff
#check @local_order_eq
#check @swap_insert
#check @insertionHomeo_apply

private theorem insert_near_real (b : Bool) (i : Fin n) {z : Position n}
    (hz : z ∈ forwardTube 2 n) (c : Point 2) :
    ∀ᶠ p : Position n × (Fin 3 → ℂ) in 𝓝 (z, SCV.realEmbed c),
      p.2 ∈ SCV.TubeDomain (edgeCone b) →
        insertComplex b i p.1 p.2 ∈ forwardTube 2 (n+1) := by
  let shift (p : Position n × (Fin 3 → ℂ)) := (p.1, p.2 - SCV.realEmbed c)
  have ht : Tendsto shift (𝓝 (z, SCV.realEmbed c)) (𝓝 (z, 0)) := by
    have hc : Continuous shift := by unfold shift; fun_prop
    simpa only [shift, sub_self] using hc.tendsto (z, SCV.realEmbed c)
  filter_upwards [ht.eventually (insertComplex_mem b i hz)] with p hp hu
  have hv : p.2 - SCV.realEmbed c ∈ SCV.TubeDomain (edgeCone b) := by
    simpa only [SCV.TubeDomain, Set.mem_ofPred_eq, Pi.sub_apply, SCV.realEmbed,
      Complex.sub_im, Complex.ofReal_im, sub_zero] using hu
  have h := (insertComplex_add_real_iff b i p.1 (p.2 - SCV.realEmbed c) c).mpr (hp hv)
  rwa [sub_add_cancel] at h

/-- One radius controls both tubes, the original germ and the spacelike
real displacements needed for the boundary test. -/
private theorem patch_radius (i : Fin n) {z : Position n} (hz : z ∈ forwardTube 2 n)
    {c : Point 2} (hc : Minkowski.Spacelike c)
    {U : Set (Position (n+1))} (hU : IsOpen U)
    (hi : insertComplex true i z (SCV.realEmbed c) ∈ U) :
    ∃ R : ℝ, 0 < R ∧ (∀ w ∈ Metric.ball c R, Minkowski.Spacelike w) ∧
      ∀ y ∈ Metric.ball z R, ∀ u ∈ Metric.ball (SCV.realEmbed c) R,
        y ∈ forwardTube 2 n ∧ insertComplex true i y u ∈ U ∧
          ∀ b, u ∈ SCV.TubeDomain (edgeCone b) →
            insertComplex b i y u ∈ forwardTube 2 (n+1) := by
  have ho : IsOpen {w : Point 2 | Minkowski.Spacelike w} := by
    apply isOpen_lt continuous_const
    unfold Minkowski.square
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  obtain ⟨s, hs, hsp⟩ := Metric.isOpen_iff.mp ho c hc
  have hz' : ∀ᶠ p : Position n × (Fin 3 → ℂ) in 𝓝 (z, SCV.realEmbed c),
      p.1 ∈ forwardTube 2 n :=
    (continuous_fst.tendsto (z, SCV.realEmbed c)).eventually
      ((UniqueCFT.Tube.isOpen_tube n).mem_nhds hz)
  have hi' : ∀ᶠ p : Position n × (Fin 3 → ℂ) in 𝓝 (z, SCV.realEmbed c),
      insertComplex true i p.1 p.2 ∈ U :=
    ((insertComplex_diff true i).continuous.tendsto (z, SCV.realEmbed c)).eventually
      (hU.mem_nhds hi)
  have ht : ∀ᶠ p : Position n × (Fin 3 → ℂ) in 𝓝 (z, SCV.realEmbed c),
      ∀ b, p.2 ∈ SCV.TubeDomain (edgeCone b) →
        insertComplex b i p.1 p.2 ∈ forwardTube 2 (n+1) :=
    eventually_all.mpr fun b => insert_near_real b i hz c
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hz'.and (hi'.and ht))
  rw [← ball_prod_same] at hball
  refine ⟨min r s, lt_min hr hs, fun _ hw =>
    hsp (Metric.ball_subset_ball (min_le_right r s) hw), ?_⟩
  intro y hy u hu
  have hpair : (y, u) ∈ Metric.ball z r ×ˢ Metric.ball (SCV.realEmbed c) r :=
    ⟨Metric.ball_subset_ball (min_le_left r s) hy, Metric.ball_subset_ball (min_le_left r s) hu⟩
  exact hball hpair

private theorem backward_near (c : Point 2) {r : ℝ} (hr : 0 < r) :
    (Metric.ball (SCV.realEmbed c) r ∩ SCV.TubeDomain (edgeCone false)).Nonempty := by
  let v := fun t : ℝ => offset false t c
  have hv : Continuous v := by
    apply continuous_pi
    intro k
    unfold v offset
    fun_prop
  have h0 : v 0 = SCV.realEmbed c := by funext k; simp [v, offset, SCV.realEmbed]
  have ht : Tendsto v (𝓝[>] 0) (𝓝 (SCV.realEmbed c)) := by
    simpa only [h0] using (hv.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨t, hp, ht'⟩ :=
    (eventually_mem_nhdsWithin.and (ht.eventually (Metric.ball_mem_nhds _ hr))).exists
  change 0 < t at hp
  refine ⟨v t, ht', ?_⟩
  change side false • (fun k => (v t k).im) ∈ Minkowski.openFutureCone 2
  have he : side false • (fun k => (v t k).im) = (fun k => if k = 0 then t else 0) := by
    funext k
    by_cases hk : k = 0 <;> simp [v, offset, side, hk]
  rw [he]
  refine ⟨by simpa using hp, ?_⟩
  simp [Minkowski.square, Minkowski.metric, dotProduct, Matrix.mulVec_diagonal]
  exact hp.ne'

/-- The swapped branch agrees on a nonempty open set in the original
coordinates, with the same transposition applied to its arguments. -/
theorem swap_patch (hJ : J.IsLocal) (hw : J.Represents W) (hs : JointSpectralSupport W)
    (l : Fin n → Λ) (a : Λ) (i : Fin n) {z : Position n} (hz : z ∈ forwardTube 2 n)
    {c : Point 2} (hc : Minkowski.Spacelike c) {U : Set (Position (n+1))}
    (hU : IsOpen U) (hi : insertComplex true i z (SCV.realEmbed c) ∈ U)
    {F : Position (n+1) → ℂ} (hF : DifferentiableOn ℂ F U)
    (he : ∀ X ∈ U ∩ forwardTube 2 (n+1), F X = point (Separation.branch W l a i true) X) :
    ∃ V : Set (Position (n+1)), IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧
      ∀ X ∈ V, X ∘ Equiv.swap i.castSucc i.succ ∈ forwardTube 2 (n+1) ∧
        F X = point (Separation.branch W l a i false) (X ∘ Equiv.swap i.castSucc i.succ) := by
  obtain ⟨R, hR, hsp, hsmall⟩ := patch_radius i hz hc hU hi
  let D := Metric.ball z R ×ˢ
    (Metric.ball (SCV.realEmbed c) (R / 8) ∩ SCV.TubeDomain (edgeCone false))
  have hD : IsOpen D :=
    Metric.isOpen_ball.prod (Metric.isOpen_ball.inter (SCV.tubeDomain_isOpen (open_edgeCone false)))
  have hsub : Metric.ball (SCV.realEmbed c) (R / 8) ⊆ Metric.ball (SCV.realEmbed c) R :=
    Metric.ball_subset_ball (div_le_self hR.le (by norm_num))
  refine ⟨insertionHomeo true i '' D, (insertionHomeo true i).isOpenMap D hD, ?_, ?_, ?_⟩
  · obtain ⟨u,hu⟩ := backward_near c (div_pos hR (by norm_num : (0 : ℝ) < 8))
    exact ⟨_, (z,u), ⟨Metric.mem_ball_self hR, hu⟩, rfl⟩
  · rintro _ ⟨⟨y,u⟩, ⟨hy, hu, _⟩, rfl⟩
    exact (hsmall y hy u (hsub hu)).2.1
  rintro _ ⟨⟨y,u⟩, ⟨hy, hu, ht⟩, rfl⟩
  simp only [insertionHomeo_apply, swap_insert]
  have hm := hsmall y hy u (hsub hu)
  refine ⟨hm.2.2 false ht, ?_⟩
  have hd : Differentiable ℂ (insertComplex true i y) :=
    (insertComplex_diff true i).comp
      (show Differentiable ℂ (fun w : Fin 3 → ℂ => (y, w)) by fun_prop)
  have hG : DifferentiableOn ℂ (fun w => F (insertComplex true i y w))
      (Metric.ball (SCV.realEmbed c) R) :=
    hF.comp hd.differentiableOn (fun w hw' => (hsmall y hy w hw').2.1)
  refine (local_order_eq hJ hw hs l a i hm.1 hR hsp
    (fun b w hw' => (hsmall y hy w hw').2.2 b) hG ?_ u ⟨hu, ht⟩).symm
  intro w hw'
  have hw'' := hsmall y hy w hw'.1
  exact (he _ ⟨hw''.2.1, hw''.2.2 true hw'.2⟩).symm

#check @swap_patch
#print axioms swap_patch

end StressTensor.IsingIII.OPE.Buffered.Tube
end
