module

public import UniqueCFT.Geometry.Pulse.Short.AffineBox
public import UniqueCFT.Conformal.Pressure.Notch
public import UniqueCFT.Conformal.Pressure.Turn
public import UniqueCFT.Conformal.Pressure.Opening.Probe
public import UniqueCFT.Conformal.Pressure.Budget.Strong
public import UniqueCFT.Entropy.Pulse.MovingLimit
import Mathlib.Tactic.Linarith

/-! An unbounded Lipschitz change costs at most twice the flat fee on
the same finite opening. The reflected comparison is applied to compact
clippings and then passed to the limit for each finite detector. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Budget

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short Set Filter
open Pulse PulseWord.Algebra UniqueCFT.Modular.Inclusion
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {K : Kinematics G} {X T : VonNeumannAlgebra H}
    {g f : Profile} {w W d : ℝ}

private theorem nesting (h : w ≤ W) : opening w ⊆ opening W := by
  rintro z ⟨⟨hl,hr⟩,hp,hq⟩
  exact ⟨⟨(neg_le_neg h).trans_lt hl,hr.trans_le h⟩,hp,hq.trans_le h⟩

private theorem exterior_of_box (G : Ground H) (hg : AffineRemote d g) (h : W ≤ d) :
    oppositeCut G.net g ≤ (G.net.alg (develop (opening W))).commutant :=
  (G.locality.opposite_le g).trans (anti (G.net.mono
    ((develop_mono (nesting h)).trans hg.box_region)))

private theorem abs_remote (hg : Remote d g) :
    AffineRemote d (Geometry.Wedge.const 0 + Capped.radiusProfile g 0) := by
  have he : Geometry.Wedge.const 0 + Capped.radiusProfile g 0 = fun x => |g x| := by
    funext x
    simp [Geometry.Wedge.const,Capped.radiusProfile]
  rw [he]
  obtain ⟨L,hl,hs⟩ := hg.slope
  exact hg.affine.smaller (fun x => (abs_abs _).le) ⟨L,hl,fun x y =>
    (abs_abs_sub_abs_le _ _).trans (hs x y)⟩

theorem affine_double (D : CutData K.system) (v : Vacuum G.vacuum)
    (hg : AffineRemote d g) (h : W ≤ d)
    (ha : Apart (G.net.alg (develop (opening W))).commutant X) :
    let T := (G.net.alg (develop (opening W))).commutant
    chargeAt G.vacuum (oppositeCut G.net g) T X ≤
      chargeAt G.vacuum (oppositeCut G.net 0) T X +
        chargeAt G.vacuum (oppositeCut G.net 0) T X := by
  let T := (G.net.alg (develop (opening W))).commutant
  obtain ⟨k,hk,_,_,he⟩ := hg.truncate
  obtain ⟨U,hu,ht⟩ := conjugate_of_limit D hg.continuous hg.subquadratic
    (fun n => (hk n).continuous) (fun n => (hk n).toRegular.subquadratic) he
  have hb : Capped.ReflectedCost G.net G.vacuum :=
    MixedCut.reflected_cost (MixedCut.of_cutData D v.unit) K v.unit
  apply chargeAt_le
  intro F hF hx
  have hp := ha.mono (exterior_of_box G hg h) hx
  have hq : ∀ᶠ n in atTop, Apart (conjugate (U n) (oppositeCut G.net g)) F := by
    refine Eventually.of_forall fun n => ?_
    rw [ht n]
    exact ha.mono (exterior_of_box G (hk n).affine h) hx
  have hi := tendsto_information_moving v.unit hF hp hu hq
  apply le_of_tendsto (ENNReal.tendsto_ofReal (hi.const_sub (mutualInfo G.vacuum F T)))
  refine Eventually.of_forall fun n => ?_
  rw [ht n]
  exact (change_le hF hx _ _ _).trans (Capped.ReflectedCost.estimate hb (c := 0) v.unit (hk n).continuous
    (hk n).toRegular.bounded (exterior_of_box G (abs_remote (hk n)) h) ha)

theorem affine_finite (D : CutData K.system) (v : Vacuum G.vacuum)
    (hi : IsolatedCost G.vacuum (planeNet G.net))
    (hw : 0 < w) (h₁ : 32*w ≤ W) (h₂ : W ≤ d) (hg : AffineRemote d g) :
    chargeAt G.vacuum (G.net.alg (opposite g))
      (G.net.alg (develop (Geometry.Pulse.Short.box W))).commutant
      (G.net.alg (develop (Geometry.Pulse.Short.box w))) ≠ ⊤ := by
  have hp : 0 < W := by linarith only [hw,h₁]
  have ht : opening w ⊆ probe (8*W) := by
    rintro z ⟨⟨hl,hr⟩,hu,hv⟩
    exact ⟨⟨by linarith only [hl,h₁,hw],by linarith only [hr,h₁,hw]⟩,hu,
      by linarith only [hv,h₁]⟩
  have he := probe_finite K v hi hp
  rw [planeNet_open _ (opening_open _),planeNet_open _ (probe_open _)] at he
  have hc := ne_top_of_le_ne_top he
    (chargeAt_mono _ _ _ (G.net.mono (develop_mono ht)))
  have h := nesting (show w ≤ W by linarith only [hw,h₁])
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hc,hc⟩)
    (affine_double D v hg h₂ (anti (G.net.mono (develop_mono h))))

end UniqueCFT.Entropy.Pressure.Budget
end
