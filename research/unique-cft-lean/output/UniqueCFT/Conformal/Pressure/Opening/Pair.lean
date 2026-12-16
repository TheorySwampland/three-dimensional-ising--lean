module

public import UniqueCFT.Conformal.Pressure.Opening.Cell
public import UniqueCFT.Conformal.Pressure.Regular
public import UniqueCFT.Entropy.Pulse.LocalUpper
import Mathlib.Tactic.Linarith

/-!
# The added pair for a signed compact background

The negative part of the remote background can enlarge the right
test. One tilted opening covers the enlargement. An independent
central opening covers the reflected comparison cut.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Opening

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short Pulse PulseWord.Algebra Set
open UniqueCFT.Modular.Inclusion Budget

def center (w : ℝ) := {x : ℝ | |x| < w}

def wings (w : ℝ) := {x : ℝ | 2*w < |x|}

theorem center_open (w : ℝ) : IsOpen (center w) :=
  isOpen_lt continuous_id.abs continuous_const

theorem wings_open (w : ℝ) : IsOpen (wings w) :=
  isOpen_lt continuous_const continuous_id.abs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {w r M : ℝ} {g f : Profile} {P Q : VonNeumannAlgebra H}

theorem center_cover (K : Kinematics G) (hh : HorizontalRemoval G.net) (hp : Propagates G.net)
    (hf : Small w f) (hr : 0 < r) (hr' : r ≤ 1) (hm : w < M) (hw : r*M ≤ w/4) :
    G.net.cut (-f) ≤ join (G.net.cut 0) (cell G.net hr (center w) M) := by
  have ho := hf.pos
  have hb : ∀ x, -M < (-f) x := fun x =>
    neg_lt_neg (by linarith only [hm,ho,hf.height x])
  have ht : ∀ x, (-f) x < 0 → ∀ y, |x-y| < r*M → y ∈ center w := by
    intro x hx y hy
    have hs := hf.support x (neg_neg_iff_pos.mp hx).ne'
    have h := abs_sub x (x-y)
    rw [sub_sub_cancel] at h
    change |y| < w
    linarith only [hs,h,hy,hw,ho]
  have hu : develop univ = univ := Set.eq_univ_of_forall (fun _ => subset_univ _)
  simpa only [hu,inter_univ,Net.cut] using
    cover K hh hp hr hr' (center_open w) isOpen_univ (ho.trans hm) hb ht

theorem wings_cover (K : Kinematics G) (hh : HorizontalRemoval G.net) (hp : Propagates G.net)
    (hg : Remote w g) (hr : 0 < r) (hr' : r ≤ 1) (hm : w < M) (hw : r*M ≤ w/4)
    (hb : ∀ x, -M < g x) :
    G.net.alg (region g ∩ develop (closure (opening w))ᶜ) ≤
      join (G.net.alg (rest w)) (cell G.net hr (wings w) M) := by
  refine cover K hh hp hr hr' (wings_open w) isClosed_closure.isOpen_compl
    (hg.pos.trans hm) hb ?_
  intro x hx y hy
  have hs : 3*w < |x| := lt_of_not_ge fun h => hx.ne (hg.flat x h)
  have h := abs_sub y (y-x)
  rw [sub_sub_cancel,abs_sub_comm y x] at h
  change 2*w < |y|
  linarith only [hs,h,hy,hw,hg.pos]

theorem pair [TopologicalSpace.SeparableSpace H]
    (K : Kinematics G) (D : CutData K.system) (v : Vacuum G.vacuum)
    (hl : Sweep.PlanarLocal (planeNet G.net)) (hh : HorizontalRemoval G.net)
    (hp : Propagates G.net) (hg : Remote w g) (hf : Small w f)
    (h₀ : join Q (G.net.alg (rest w)) = G.net.cut 0)
    (h₁ : join P (G.net.alg (rest w)) = G.net.cut f)
    (hr : 0 < r) (hr' : r ≤ 1) (hm : w < M) (hw : r*M ≤ w/4)
    (hb : ∀ x, -M < g x) :
    AddedPair G.vacuum P Q (G.net.alg (region g ∩ develop (closure (opening w))ᶜ))
      (G.net.alg (rest w)) (cell G.net hr (center w) M) (cell G.net hr (wings w) M)
      (G.net.cut (-f)) := by
  have hd : Disjoint (center w) (wings w) := by
    apply disjoint_left.mpr
    rintro x (hx : |x| < w) (hy : 2*w < |x|)
    linarith only [hx,hy,hg.pos]
  have ha := base_apart K hl hr (wings_open w) M
  have he := ha.join_left (cell_apart K hl hr (center_open w) (wings_open w) hd M)
  have hu := center_cover K hh hp hf hr hr' hm hw
  refine ⟨wings_cover K hh hp hg hr hr' hm hw hb,?_,?_,?_,
    rest_approx hl _,cell_approx K hl hr (wings_open w) M,?_⟩
  · rwa [h₀]
  · exact ha.mono (G.net.mono inter_subset_left) le_rfl
  · rwa [h₀]
  · have hdir : Direction f := ⟨hf.nonneg,hf.continuous,_,hf.height⟩
    rw [h₁,h₀]
    simpa only [neg_add_cancel,zero_add] using
      profile_charge_mixed D v.unit hdir.allowed_neg hdir hdir (he.mono hu le_rfl)

end UniqueCFT.Entropy.Pressure.Opening
end
