module

public import UniqueCFT.Conformal.Pressure.Variation.Focus
import Mathlib.Tactic.Linarith

/-! The two charts retain their original width. For the actual
split one can choose any common opening between one and two times
that width, in particular outside the exceptional widths. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short PulseWord PulseWord.Algebra
open UniqueCFT.Modular.Inclusion Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H} {K : Kinematics G}
    {R h τ k x c w w₁ t : ℝ}
    {u : Frames G.net G.vacuum h τ k} {C₀ : DiskSeam u R}
    {V : RailMotion G.net G.vacuum R} {s : Speed R h τ k} {l p q r l' r' : Path}
    {he : Path.endpoint p = Path.endpoint q} {hw : Path.Straight (l++p++r)}
    {hw' : Path.Straight (l'++p++r')} {m n : Index s p q} {i : Bool}

private theorem widened {g f : Profile} {A A' B : Set Point}
    (h : Window w g f A A' B) (e : w₁ ∈ Ioo w (2*w)) : AffineRemote w₁ g ∧ Small w₁ f := by
  have hw := h.small.pos
  refine ⟨⟨hw.trans e.1,h.remote.slope,fun _ hx => h.remote.flat _ ?_,fun z hz hu =>
    h.remote.project z ?_ ?_⟩,hw.trans e.1,h.small.continuous,h.small.nonneg,
    fun x => (h.small.height x).trans ?_,fun x hx => (h.small.support x hx).trans ?_⟩
  · linarith only [hw,e.2,hx]
  · linarith only [hw,e.2,hz]
  · linarith only [hw,e.2,hu]
  · linarith only [e.1]
  · linarith only [e.1]

theorem Chart.focused_wide (a : Chart he hw m n i x c w t) (C : CutData K.system)
    (d : Rejoins C₀ V s) (D : RailSchedule G.net G.vacuum R) (v : Vacuum G.vacuum)
    (hs : Segments d D v) (hh : HorizontalRemoval G.net)
    (hr : Sweep.PlanarRigid G.vacuum (planeNet G.net)) (hp : Propagates G.net)
    (hm : m ≤ n) (heq : m.val (!i) = n.val (!i))
    (e : w₁ ∈ Ioo w (2*w))
    (hc : Sliced G.net G.vacuum w₁ (skyline s l p r m.val i x c t) (rise m.val n.val i x t)
      (view p m.val R h τ k i x c t) (view p n.val R h τ k i x c t) (screen he hw m i x c t)) :
    Nonempty (Focused ((placement d he hw D v).wedge i hm (moving_eq d he hw D v heq))
      (lensMap K v.unit V u l i x c a.positive) w₁ (rise m.val n.val i x t)
      (G.net.alg (view p m.val R h τ k i x c t ∩ Short.outside w₁))) := by
  let j := lensEquiv R h τ k l i x c a.positive
  exact Focused.of_slice _ _ j.continuous j.surjective C hh hr hp (widened a.window e).1
    (widened a.window e).2 (a.map_initial K d D v hs) (a.map_final K d D v hs) (a.map_screen K d D v)
    (a.map_old K d D v) (a.map_new K d D v) hc

theorem Chart.matched_wide (a : Chart he hw m n i x c w t) (b : Chart he hw' m n i x c w t)
    (C : CutData K.system) (d : Rejoins C₀ V s) (D : RailSchedule G.net G.vacuum R)
    (v : Vacuum G.vacuum) (hs : Segments d D v) (ha : AffinePrices G)
    (hh : HorizontalRemoval G.net) (hr : Sweep.PlanarRigid G.vacuum (planeNet G.net))
    (hp : Propagates G.net) (hm : m ≤ n) (heq : m.val (!i) = n.val (!i))
    (e : w₁ ∈ Ioo w (2*w))
    (hc : Sliced G.net G.vacuum w₁ (skyline s l p r m.val i x c t) (rise m.val n.val i x t)
      (view p m.val R h τ k i x c t) (view p n.val R h τ k i x c t) (screen he hw m i x c t))
    (hc' : Sliced G.net G.vacuum w₁ (skyline s l' p r' m.val i x c t) (rise m.val n.val i x t)
      (view p m.val R h τ k i x c t) (view p n.val R h τ k i x c t) (screen he hw' m i x c t)) :
    Matched (placement d he hw D v) (placement d he hw' D v) (m,m) (n,n) := by
  obtain ⟨x₁⟩ := a.focused_wide C d D v hs hh hr hp hm heq e hc
  obtain ⟨x₂⟩ := b.focused_wide C d D v hs hh hr hp hm heq e hc'
  exact matched_of_focus (i := (m,m)) (j := (n,n)) v ha (widened a.window e).2 x₁ x₂

end UniqueCFT.Entropy.Pulse.Variation
end
