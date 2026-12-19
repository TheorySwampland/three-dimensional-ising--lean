module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Order.Direction
public import StressTensor.IsingIII.WardCharge.Observable.Local.Separation.Relative
import OSReconstruction.SCV.LocalBoundaryUniqueness

/-! A holomorphic germ through a spacelike relative edge agrees with
the adjacent order on a smaller ball. All exterior points stay fixed
inside the forward tube during the boundary comparison. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open OSReconstruction MeasureTheory Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTInfra.Foundation.Tube StressTensor.IsingIII.WardCharge.Observable.Local
open scoped Topology

variable {n : ℕ} {H Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : JointField 2 H Λ} {W : JointDistribution 2 Λ}

#check @SCV.continuousAt_realMollifyLocal_of_real_support
#check @SCV.local_eq_of_distributional_boundary_pairing
#check @relative_ray_limit
#check @Separation.relative_eq

/-- A compact real test sees the ordinary boundary pairing of a germ
that agrees with the branch on its side of the relative tube. -/
private theorem ray_limit_of_germ {c : Point 2} {R : ℝ} {F G : (Fin 3 → ℂ) → ℂ}
    (hG : ContinuousOn G (Metric.ball (SCV.realEmbed c) R))
    (he : ∀ u ∈ Metric.ball (SCV.realEmbed c) R ∩ SCV.TubeDomain (edgeCone true),
      F u = G u)
    {g : SchwartzMap (Point 2) ℂ} (hg : HasCompactSupport ⇑g)
    (hs : tsupport ⇑g ⊆ Metric.ball c R)
    {η : Point 2} (hη : η ∈ edgeCone true) :
    Tendsto (fun ε : ℝ => ∫ x : Point 2,
      F (fun k => (x k : ℂ) + (ε : ℂ) * (η k : ℂ) * Complex.I) * g x)
      (𝓝[>] 0) (𝓝 (∫ x, G (SCV.realEmbed x) * g x)) := by
  have hr : ∀ x ∈ tsupport ⇑g, SCV.realEmbed x ∈ Metric.ball (SCV.realEmbed c) R := by
    intro x hx
    have hsub : SCV.realEmbed x - SCV.realEmbed c = SCV.realEmbed (x - c) := by
      ext k
      simp [SCV.realEmbed]
    simpa only [Metric.mem_ball, dist_eq_norm, hsub, SCV.norm_realEmbed_eq] using hs hx
  let v (ε : ℝ) (k : Fin 3) := (ε : ℂ) * (η k : ℂ) * Complex.I
  have hv : Continuous v := by unfold v; fun_prop
  have h0 : v 0 = 0 := by funext k; simp [v]
  have ht : Tendsto v (𝓝[>] 0) (𝓝 0) := by
    simpa only [h0] using (hv.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hm := SCV.continuousAt_realMollifyLocal_of_real_support G _
    Metric.isOpen_ball hG g hg hr
  have hlim := hm.tendsto.comp ht
  have hm0 : SCV.realMollifyLocal G g 0 = ∫ x, G (SCV.realEmbed x) * g x := by
    simp [SCV.realMollifyLocal]
  rw [hm0] at hlim
  have hsmall : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x ∈ tsupport ⇑g,
      v ε + SCV.realEmbed x ∈ Metric.ball (SCV.realEmbed c) R := by
    apply hg.isCompact.eventually_forall_of_forall_eventually
    intro x hx
    have hc : Continuous (fun p : ℝ × Point 2 => v p.1 + SCV.realEmbed p.2) :=
      (hv.comp continuous_fst).add (SCV.continuous_realEmbed.comp continuous_snd)
    exact hc.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds
      (by simpa only [h0, zero_add] using hr x hx))
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hsmall] with ε hε hεs
  change (∫ x, G (v ε + SCV.realEmbed x) * g x) = _
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : g x = 0
  · simp only [hx, mul_zero]
  have hvx : v ε + SCV.realEmbed x =
      (fun k => (x k : ℂ) + (ε : ℂ) * (η k : ℂ) * Complex.I) := by
    funext k
    exact add_comm _ _
  have hu : v ε + SCV.realEmbed x ∈ SCV.TubeDomain (edgeCone true) := by
    change (fun k => (v ε k + (x k : ℂ)).im) ∈ edgeCone true
    simpa [v, Pi.smul_def] using cone_edgeCone true η hη ε hε
  rw [← hvx, he _ ⟨hεs x (subset_tsupport _ hx), hu⟩]

/-- For a spacelike relative ball the germ on the order after the
anchor determines the branch before the anchor as well. -/
theorem local_order_eq (hJ : J.IsLocal) (hw : J.Represents W) (hs : JointSpectralSupport W)
    (l : Fin n → Λ) (a : Λ) (i : Fin n) {z : Position n} (hz : z ∈ forwardTube 2 n)
    {c : Point 2} {R : ℝ} (hR : 0 < R)
    (hsp : ∀ w ∈ Metric.ball c R, Minkowski.Spacelike w)
    (hin : ∀ b u, u ∈ Metric.ball (SCV.realEmbed c) R → u ∈ SCV.TubeDomain (edgeCone b) →
      insertComplex b i z u ∈ forwardTube 2 (n+1))
    {G : (Fin 3 → ℂ) → ℂ} (hG : DifferentiableOn ℂ G (Metric.ball (SCV.realEmbed c) R))
    (he : ∀ u ∈ Metric.ball (SCV.realEmbed c) R ∩ SCV.TubeDomain (edgeCone true),
      point (Separation.branch W l a i true) (insertComplex true i z u) = G u) :
    ∀ u ∈ Metric.ball (SCV.realEmbed c) (R / 8) ∩ SCV.TubeDomain (edgeCone false),
      point (Separation.branch W l a i false) (insertComplex false i z u) = G u := by
  have hi : Differentiable ℂ (insertComplex false i z) :=
    (insertComplex_diff false i).comp
      (show Differentiable ℂ (fun u : Fin 3 → ℂ => (z, u)) by fun_prop)
  have hF : DifferentiableOn ℂ (fun u =>
      point (Separation.branch W l a i false) (insertComplex false i z u))
      (Metric.ball (SCV.realEmbed c) R ∩ SCV.TubeDomain (edgeCone false)) :=
    (point_differentiableOn (Separation.branch W l a i false)).comp hi.differentiableOn
      (fun u hu => hin false u hu.1 hu.2)
  refine SCV.local_eq_of_distributional_boundary_pairing (open_edgeCone false)
    (fun t ht y hy => cone_edgeCone false y hy t ht) c hR hF hG ?_
  intro g hg hgc η hη
  have hneg : -η ∈ edgeCone true := by simpa [edgeCone, side] using hη
  have hp := relative_ray_limit (D := Separation.branch W l a i true)
    (joint_spectrum hs _ _) true i g hg hz (-η) hneg
  have hb := ray_limit_of_germ (F := fun u =>
    point (Separation.branch W l a i true) (insertComplex true i z u))
    hG.continuousOn he hg hgc hneg
  have hm := relative_ray_limit (D := Separation.branch W l a i false)
    (joint_spectrum hs _ _) false i g hg hz η hη
  rw [Separation.relative_eq hJ hw l a i hg (fun w hw' => hsp w (hgc hw')),
    tendsto_nhds_unique hp hb] at hm
  exact hm

#check @local_order_eq
#print axioms local_order_eq

end StressTensor.IsingIII.OPE.Buffered.Tube
end
