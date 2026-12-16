module

public import UniqueCFT.Lattice.Curve.CrossingReading
public import UniqueCFT.Lattice.Curve.CrossingEdge
public import UniqueCFT.Lattice.Curve.Straighten
public import UniqueCFT.Lattice.Curve.Separator
public import UniqueCFT.Geometry.Kelvin.Orientation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! At each free crossing, inversion makes the local side strictly
convex. The oriented tangent coordinate and the rectangular level
function have the same sign along the transformed frontier. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve.CrossingScale

open Set Metric Narrow Planar Geometry.Kelvin Filter
open scoped Topology ComplexConjugate

variable {U W V : Set ℂ} {l κ b K ρ : ℝ} {q p e : ℂ}
    (g : CrossingScale l κ b K ρ) (h : RelativeData U W V q e l κ b K ρ)

include h

theorem near_crossing (hp : p ∈ g.crossings U V q e) :
    ∃ i : Bool, ∀ᶠ z in 𝓝 p, g.wall q e z = orientSide i (lateral e (z-p)) := by
  have hl : Continuous (fun z => lateral e (z-q)) := by unfold lateral; fun_prop
  have hd : Continuous (fun z => dot e (z-q)) := by unfold dot; fun_prop
  have h₁ : ∀ᶠ z in 𝓝 p, -g.a < 2*ρ - |lateral e (z-q)| := by
    apply (isOpen_lt continuous_const (continuous_const.sub hl.abs)).mem_nhds
    change -g.a < 2*ρ - |lateral e (p-q)|
    rw [g.edge h hp,sub_self]
    exact neg_neg_of_pos g.length
  have h₂ : ∀ᶠ z in 𝓝 p, 2*ρ - |lateral e (z-q)| < g.a - |dot e (z-q)| := by
    apply (isOpen_lt (continuous_const.sub hl.abs) (continuous_const.sub hd.abs)).mem_nhds
    change 2*ρ - |lateral e (p-q)| < g.a - |dot e (p-q)|
    rw [g.edge h hp,sub_self]
    exact sub_pos.mpr (g.axial_strict h hp)
  have he := g.edge h hp
  rcases le_total 0 (lateral e (p-q)) with hx|hx
  · rw [abs_of_nonneg hx] at he
    have hh : 0 < lateral e (p-q) := by linarith only [he,g.probe]
    refine ⟨false,?_⟩
    filter_upwards [h₁,h₂,hl.continuousAt.eventually (lt_mem_nhds hh)] with z ha hb hz
    rw [wall,min_eq_right hb.le,max_eq_right ha.le,abs_of_pos hz,
      ← sub_sub_sub_cancel_right z p q,lateral_sub e (z-q) (p-q),he]
    simp [orientSide]
  · rw [abs_of_nonpos hx] at he
    have hh : lateral e (p-q) < 0 := by linarith only [he,g.probe]
    refine ⟨true,?_⟩
    filter_upwards [h₁,h₂,hl.continuousAt.eventually (gt_mem_nhds hh)] with z ha hb hz
    rw [wall,min_eq_right hb.le,max_eq_right ha.le,abs_of_neg hz,
      ← sub_sub_sub_cancel_right z p q,lateral_sub e (z-q) (p-q)]
    change 2*ρ - -lateral e (z-q) = lateral e (z-q) - lateral e (p-q)
    linarith only [he]

theorem crossing_sign (hp : p ∈ g.crossings U V q e) :
    let B := g.image q e (U ∩ g.region q e)
    let y := g.cut q e p
    ∃ n : ℂ, ∃ hn : ConvexAt B y n, ∃ i : Bool,
      ∀ᶠ z in 𝓝 y, z ∈ frontier B →
        SameSign (g.reading q e z) (orientSide i (rotation (straight n hn.unit) (z-y)).re) := by
  let c := g.center q e
  have he := h.into.unit
  obtain ⟨_,n,hn,ht⟩ := g.crossing_normal h hp
  have hd := (g.crossing_distance h hp).2.trans g.central
  rw [dist_eq_norm] at hd
  have hG := g.wall_inside he hp.2.ge
  have hA := hn.inter (axialTube.open_set.mem_nhds hG)
  have hc := hA.punctured_convex he g.density g.small ht g.positive g.bend hd.le
  have hm : p - c ≠ 0 := sub_ne_zero.mpr fun hh =>
    g.point_bound q he (show c ∈ closure (g.region q e) from hh ▸ subset_closure hG)
  have hs := hc.inverted_sign hm hn.unit he g.density g.small ht
  have hy : g.cut q e p ≠ 0 := fun hh =>
    hm (involutive.injective (hh.trans inv_zero.symm))
  have hh : Tendsto (g.point q e) (𝓝 (g.cut q e p)) (𝓝 p) := by
    have ht : ContinuousAt (g.point q e) (g.cut q e p) :=
      continuousAt_const.add (continuousAt_inv hy)
    simpa only [g.point_cut] using ht.tendsto
  obtain ⟨i,hi⟩ := g.near_crossing h hp
  refine ⟨_,hc,!i,?_⟩
  filter_upwards [hs,hh.eventually hi,eventually_ne_nhds hy] with z hz hi hz'
  intro hzb
  have hsign := hz hzb
  rw [g.reading_eq q e hz',hi]
  cases i
  · simpa only [SameSign,orientSide,point,center,lateral,cut,Bool.not_false,Bool.false_eq_true,↓reduceIte,
      Left.neg_pos_iff,Left.neg_neg_iff] using And.intro hsign.2 hsign.1
  · simpa only [SameSign,orientSide,point,center,lateral,cut,Bool.not_true,Bool.false_eq_true,↓reduceIte,
      Left.neg_pos_iff,Left.neg_neg_iff] using hsign

end UniqueCFT.Entropy.Sweep.Curve.CrossingScale
end
