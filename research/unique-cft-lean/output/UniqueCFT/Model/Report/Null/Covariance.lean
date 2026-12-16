module

public import UniqueCFT.Model.Report.Null.Letter
public import UniqueCFT.Lattice.Report.Null.Covariance
import UniqueCFT.Analysis.HarmonicProfile
import UniqueCFT.Entropy.Contact.SeamRecovery
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Linarith

/-! Pass the conditional covariance estimate through a single realization
of the field and the recorded letters, then approximate both fields in
their own local spaces. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open MeasureTheory Lift Filter Projection
open UniqueCFT.Radial (Ambient localSpace)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)
open scoped Classical Topology RealInnerProductSpace BoundedContinuousFunction

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {i : P.menu.I}
    {μ : FieldLaw} {n : ℕ} {hn : 0 < n} {Δ : ℝ} {K : Kernel P.menu.A}
    {k : ℕ} {S : Finset Site} {A B r : ℝ}

private theorem joint_limit {u : Ambient μ} {v : ℕ → Ambient μ}
    (hv : Tendsto v atTop (𝓝 u)) {F : TemperedField → ℝ}
    (hF : MemLp F 2 μ.toMeasure) :
    Tendsto (fun m => ∫ X, v m X * F X ∂μ.toMeasure) atTop
      (𝓝 (∫ X, u X * F X ∂μ.toMeasure)) := by
  have he (z : Ambient μ) : (∫ X, z X * F X ∂μ.toMeasure) = ⟪hF.toLp F,z⟫ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hF.coeFn_toLp] with X hX
    rw [Real.inner_apply,hX,mul_comm]
  simp_rw [he]
  exact tendsto_const_nhds.inner (𝕜 := ℝ) hv

private def joined {α : Type} [Fintype α] (μ : FieldLaw) (K : Kernel α)
    (S : Finset Site) (x : Site → α) (u G : Ambient μ) : ℝ :=
  (∫ X, u X * G X * Lift.record K S x X ∂μ.toMeasure) / mass μ K S x -
    mean μ K S x u * mean μ K S x G

private theorem joined_swap (x : Site → P.menu.A) (u G : Ambient μ) :
    joined μ K S x u G = joined μ K S x G u := by
  unfold joined
  rw [mul_comm (mean μ K S x u)]
  simp_rw [mul_comm (u _) (G _)]

private theorem joined_limit {R : ℝ} (hL : Local K R) (S : Finset Site)
    (x : Site → P.menu.A) (G : Ambient μ) {u : Ambient μ} {v : ℕ → Ambient μ}
    (hv : Tendsto v atTop (𝓝 u)) :
    Tendsto (fun m => joined μ K S x (v m) G) atTop (𝓝 (joined μ K S x u G)) := by
  have hr := bounded_record hL μ S x
  obtain ⟨C,hC⟩ := hr.bound
  have hm : MemLp (Lift.record K S x) 2 μ.toMeasure :=
    MemLp.of_bound hr.measurable C hC
  have hp := (joint_limit hv (hr.mul_memLp (Lp.memLp G))).div_const (mass μ K S x)
  have ht := (joint_limit hv hm).div_const (mass μ K S x)
  simp only [joined,mul_assoc]
  exact hp.sub (ht.mul_const (mean μ K S x G))

theorem window_covariance (h : Lift.Fixed P i μ n hn Δ K) (hk : 10 ≤ k)
    (hr : r ≤ (k:ℝ)/4) (hs : box (2*k) ⊆ S) (x : Site → P.menu.A) (u G : Ambient μ)
    {F H : TemperedField → ℝ} (hF : Coupling.Reserve.Window (Radial.inside r) F)
    (hH : Coupling.Reserve.Window (Radial.outside (8*(k:ℝ))) H)
    (hA : 0 < A) (hB : 0 < B) (hf : ∀ X, |F X| ≤ A) (hg : ∀ X, |H X| ≤ B)
    (hu : u =ᵐ[μ.toMeasure] F) (hG : G =ᵐ[μ.toMeasure] H) :
    |(∫ X, u X * G X * Lift.record K S x X ∂μ.toMeasure) / mass μ K S x -
      mean μ K S x u * mean μ K S x G| ≤
      A*B*(3*Reach.budget (k/2) (box (2*k)) (box (2*k))) := by
  obtain ⟨_,_,_,hL⟩ := h.support
  obtain ⟨s,W,_,_,he⟩ := h.realized
  obtain ⟨f,rfl⟩ := hF.bounded
  obtain ⟨g,rfl⟩ := hH.bounded
  have hm := he S x (1 : TemperedField →ᵇ ℝ)
  simp only [FunLike.coe_one,Pi.one_apply,one_mul] at hm
  have hpair : Tendsto (fun j => weightedMean ν (Instrument.likelihood (W j).copies S x)
      (fun σ => f (normalizedMagnetization ν p (s j:ℝ)⁻¹ σ) *
        g (normalizedMagnetization ν p (s j:ℝ)⁻¹ σ))) atTop
      (𝓝 ((∫ X, u X * G X * Lift.record K S x X ∂μ.toMeasure) / mass μ K S x)) := by
    have hz : (∫ X, u X * G X * Lift.record K S x X ∂μ.toMeasure) =
        ∫ X, (f*g) X * Lift.record K S x X ∂μ.toMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [hu,hG] with X hx hy
      rw [hx,hy]
      rfl
    rw [hz]
    refine ((he S x (f*g)).div hm (mass_pos hL μ S x).ne').congr fun j => ?_
    unfold weightedMean
    simp only [Pi.div_apply,FunLike.coe_mul,Pi.mul_apply,mul_comm]
  refine le_of_tendsto' ((hpair.sub
    ((mixed_mean hL he S x f hu).mul (mixed_mean hL he S x g hG))).abs) (fun m => ?_)
  have hv : ∀ z ∈ Radial.inside r, ‖z‖ ≤ ((k/2-1 : ℕ):ℝ) := by
    intro z hz
    have hnat : k ≤ 4*(k/2-1) := by omega
    have hreal : (k:ℝ) ≤ 4*((k/2-1:ℕ):ℝ) := by exact_mod_cast hnat
    exact (norm_le_euclidean_radius z).trans ((show radius z < r from hz).le.trans
      (by linarith only [hr,hreal]))
  have hpos := (W m).pos
  have hl := cell_cover hpos hv hF ν p
  rw [show k/2-1+1=k/2 by omega] at hl
  obtain ⟨T,hT,ht⟩ := hH.spin ν p (show 0 < (s m:ℝ)⁻¹ by positivity)
  have hd : Disjoint T (Gauge.region (s m) (box (2*k))) := by
    refine Finset.disjoint_left.mpr fun j hj hj' => ?_
    have hsub : box (2*k) ⊆ box (2*k+(2*k)/2) := fun _ hz =>
      mem_box_iff_latticeRadius_le.mpr
        ((mem_box_iff_latticeRadius_le.mp hz).trans (Nat.le_add_right _ _))
    have hb := region_radius (k:=2*k) (by omega) hpos (Gauge.region_mono _ hsub hj')
    have ha : 8*(k:ℝ) < radius (latticePoint (s m:ℝ)⁻¹ j) := hT j hj
    push_cast at hb
    linarith only [ha,hb]
  exact spin_covariance (W m) x hs hd hl ht hA hB.le (fun _ => hf _) (fun _ => hg _)

theorem covariance_bound (h : Lift.Fixed P i μ n hn Δ K) (hk : 10 ≤ k)
    (hr : r ≤ (k:ℝ)/4) (hs : box (2*k) ⊆ S) (x : Site → P.menu.A) (u G : Ambient μ)
    (hu : u ∈ localSpace μ (Radial.inside r))
    (hG : G ∈ localSpace μ (Radial.outside (8*(k:ℝ))))
    (hA : 0 < A) (hB : 0 < B) (h₁ : ∀ᵐ X ∂μ.toMeasure, |u X| ≤ A)
    (h₂ : ∀ᵐ X ∂μ.toMeasure, |G X| ≤ B) :
    |(∫ X, u X * G X * Lift.record K S x X ∂μ.toMeasure) / mass μ K S x -
      mean μ K S x u * mean μ K S x G| ≤
      A*B*(3*Reach.budget (k/2) (box (2*k)) (box (2*k))) := by
  obtain ⟨_,_,_,hL⟩ := h.support
  obtain ⟨v,hv,hv'⟩ := clip_window hA.le hu h₁
  obtain ⟨w,hw,hw'⟩ := clip_window hB.le hG h₂
  refine le_of_tendsto' (joined_limit hL S x G hv).abs (fun l => ?_)
  rw [joined_swap]
  refine le_of_tendsto' (joined_limit hL S x (v l) hw).abs (fun m => ?_)
  rw [joined_swap]
  obtain ⟨F,hF,hf,hvF⟩ := hv' l
  obtain ⟨H,hH,hg,hwH⟩ := hw' m
  exact window_covariance h hk hr hs x (v l) (w m) hF hH hA hB hf hg hvF hwH

end UniqueCFT.Report.Null
end
