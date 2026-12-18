module

public import StressTensor.Shear.Matrix.Pair
public import StressTensor.Shear.Fusion.Record
public import StressTensor.Joint.Probe.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A magnetic pair at zero and z recorded on the sphere of radius four.
The two auxiliary radii may be chosen independently. -/

@[expose] public section
noncomputable section
namespace StressTensor.Shear.Element

open MeasureTheory UniqueCFT.Radial UniqueCFT.Coupling QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.Joint.Probe
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {Δ r s t q : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hcf : IsConformalField μ Δ)
    {m : Space μ} {z : Point 2} {A B G : Ambient μ}

def cluster (m : Space μ) (z : Point 2) (r s : ℝ) : Ambient μ :=
  packet (μ := μ) (point hμ hs m 0 r) (point hμ hs m z s)

def pair (m : Space μ) (z : Point 2) : Space μ :=
  shell hs 4 (cluster hμ hs m z (radius z / 4) (radius z / 4))

theorem packet_inner (hA : Bounded A) (hB : Bounded B) (G : Ambient μ) :
    ⟪packet (μ := μ) A B,G⟫ = ⟪A,packet (μ := μ) B G⟫ := by
  rw [L2.inner_def,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [packet_ae hA B,packet_ae hB G] with ω ha hb
  rw [Real.inner_apply,Real.inner_apply,ha,hb,mul_assoc]

theorem packet_swap (hA : Bounded A) (hB : Bounded B) :
    packet (μ := μ) A B = packet (μ := μ) B A := by
  apply Lp.ext
  filter_upwards [packet_ae hA B,packet_ae hB A] with ω ha hb
  rw [ha,hb,mul_comm]

theorem point_in (m : Space μ) (hr : 0 < r) (hb : radius z + r ≤ s) :
    point hμ hs m z r ∈ localSpace μ (inside s) := by
  rw [← insideAt_zero]
  exact localSpace_mono μ (insideAt_subset (by rw [sub_zero,add_comm];exact hb))
    (point_inside hμ hs m z hr)

theorem cluster_inside (hm : Mode hs Δ m) (hz : radius z < 2)
    (hr : 0 < r) (hs' : 0 < s) (hb : r + s ≤ radius z) :
    cluster hμ hs m z r s ∈ localSpace μ (inside 4) := by
  apply packet_local (point_bounded hμ hs hm 0 r)
  · exact point_in hμ hs m hr (by rw [show radius (0:Point 2) = 0 by simp [radius]]; linarith)
  exact point_in hμ hs m hs' (by linarith)

theorem cluster_shrink (hm : Mode hcf.1 Δ m) (hz : radius z < 2)
    (ht : 0 < t) (hq : 0 < q) (hr : t ≤ r) (hs : q ≤ s) (hb : r+s ≤ radius z)
    (hG : G ∈ localSpace μ (outside 4)) :
    ⟪cluster hμ hcf.1 m z t q,G⟫ = ⟪cluster hμ hcf.1 m z r s,G⟫ := by
  have hr' := ht.trans_le hr
  have hs' := hq.trans_le hs
  have h0 : G ∈ localSpace μ (outsideAt 0 r) := by
    rw [outsideAt_zero]
    exact localSpace_mono μ (fun _ h => lt_of_le_of_lt (by linarith : r ≤ 4) h) hG
  have hz' : G ∈ localSpace μ (outsideAt z s) := by
    rw [← outsideAt_zero] at hG
    exact localSpace_mono μ (outsideAt_subset (by rw [sub_zero]; linarith)) hG
  have ha : point hμ hcf.1 m z q ∈ localSpace μ (outsideAt 0 r) :=
    localSpace_mono μ (separated_ball (by rw [radius_sub,sub_zero]; linarith))
      (point_inside hμ hcf.1 m z hq)
  have hd : point hμ hcf.1 m 0 r ∈ localSpace μ (outsideAt z s) :=
    localSpace_mono μ (separated_ball (by rw [sub_zero,add_comm]; exact hb))
      (point_inside hμ hcf.1 m 0 hr')
  have hc (w : Point 2) (a : ℝ) := point_bounded hμ hcf.1 hm w a
  calc
    _ = ⟪cluster hμ hcf.1 m z r q,G⟫ := by
      rw [cluster,cluster,packet_inner (hc _ _) (hc _ _),packet_inner (hc _ _) (hc _ _)]
      exact point_pair hμ hcf hm ht hr (packet_local (hc _ _) ha h0)
    _ = _ := by
      rw [cluster,cluster,packet_swap (hc 0 r) (hc z q),packet_swap (hc 0 r) (hc z s),
        packet_inner (hc _ _) (hc _ _),packet_inner (hc _ _) (hc _ _)]
      exact point_pair hμ hcf hm hq hs (packet_local (hc _ _) hd hz')

theorem pair_width (hm : Mode hcf.1 Δ m) (hz : radius z < 2)
    (hr : 0 < r) (hs : 0 < s) (hb : r+s ≤ radius z) :
    pair hμ hcf.1 m z = shell hcf.1 4 (cluster hμ hcf.1 m z r s) := by
  have hp : 0 < radius z / 4 := by linarith
  apply ext_inner_right ℝ
  intro v
  have hv : place hμ hcf.1 0 4 v.val ∈ localSpace μ (outside 4) := by
    rw [← outsideAt_zero]
    exact place_outside hμ hcf.1 _ (by norm_num) (below_outside μ v.property)
  have hh {a b : ℝ} := cluster_shrink (r:=a) (s:=b) (G:=place hμ hcf.1 0 4 v.val) hμ hcf hm hz (lt_min hp hr) (lt_min hp hs)
  rw [pair,Fusion.shell_zero hμ,Fusion.shell_zero hμ]
  have hh' : radius z / 4 + radius z / 4 ≤ radius z := by linarith
  refine (real_inner_comm _ _).trans (Eq.trans ?_ (real_inner_comm _ _))
  exact (hh (min_le_left _ _) (min_le_left _ _) hh' hv).symm.trans
    (hh (min_le_right _ _) (min_le_right _ _) hb hv)

end StressTensor.Shear.Element
end
