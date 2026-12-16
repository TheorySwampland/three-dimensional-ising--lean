module

public import UniqueCFT.Conformal.Pressure.Variation.Direct
public import UniqueCFT.Conformal.Pressure.Variation.ChartMap
public import UniqueCFT.Entropy.Pulse.Variation.Lens

/-! A common marked interval in the two placements. The same two
zoomed middle pieces give the same algebraic remainder. The signed
backgrounds and the two outer changes of frame can differ. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short PulseWord PulseWord.Algebra
open UniqueCFT.Modular.Inclusion Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H} {K : Kinematics G}
    {R h τ k x c w t : ℝ}
    {u : Frames G.net G.vacuum h τ k} {C₀ : DiskSeam u R}
    {V : RailMotion G.net G.vacuum R} {s : Speed R h τ k} {l p q r l' r' : Path}
    {he : Path.endpoint p = Path.endpoint q} {hw : Path.Straight (l++p++r)}
    {hw' : Path.Straight (l'++p++r')} {m n : Index s p q} {i : Bool}

theorem Chart.focused (a : Chart he hw m n i x c w t) (C : CutData K.system)
    (d : Rejoins C₀ V s) (D : RailSchedule G.net G.vacuum R) (v : Vacuum G.vacuum)
    (hs : Segments d D v) (hh : HorizontalRemoval G.net)
    (hr : Sweep.PlanarRigid G.vacuum (planeNet G.net)) (hp : Propagates G.net)
    (hm : m ≤ n) (heq : m.val (!i) = n.val (!i))
    (hc : Sliced G.net G.vacuum w (skyline s l p r m.val i x c t) (rise m.val n.val i x t)
      (view p m.val R h τ k i x c t) (view p n.val R h τ k i x c t) (screen he hw m i x c t)) :
    Nonempty (Focused ((placement d he hw D v).wedge i hm (moving_eq d he hw D v heq))
      (lensMap K v.unit V u l i x c a.positive) w (rise m.val n.val i x t)
      (G.net.alg (view p m.val R h τ k i x c t ∩ Short.outside w))) := by
  let e := lensEquiv R h τ k l i x c a.positive
  exact Focused.of_slice _ _ e.continuous e.surjective C hh hr hp a.window.remote_small
    a.window.small (a.map_initial K d D v hs) (a.map_final K d D v hs) (a.map_screen K d D v)
    (a.map_old K d D v) (a.map_new K d D v) hc

theorem Chart.matched (a : Chart he hw m n i x c w t) (b : Chart he hw' m n i x c w t)
    (C : CutData K.system) (d : Rejoins C₀ V s) (D : RailSchedule G.net G.vacuum R)
    (v : Vacuum G.vacuum) (hs : Segments d D v) (ha : AffinePrices G)
    (hh : HorizontalRemoval G.net) (hr : Sweep.PlanarRigid G.vacuum (planeNet G.net))
    (hp : Propagates G.net) (hm : m ≤ n) (heq : m.val (!i) = n.val (!i))
    (hc : Sliced G.net G.vacuum w (skyline s l p r m.val i x c t) (rise m.val n.val i x t)
      (view p m.val R h τ k i x c t) (view p n.val R h τ k i x c t) (screen he hw m i x c t))
    (hc' : Sliced G.net G.vacuum w (skyline s l' p r' m.val i x c t) (rise m.val n.val i x t)
      (view p m.val R h τ k i x c t) (view p n.val R h τ k i x c t) (screen he hw' m i x c t)) :
    Matched (placement d he hw D v) (placement d he hw' D v) (m,m) (n,n) := by
  obtain ⟨x₁⟩ := a.focused C d D v hs hh hr hp hm heq hc
  obtain ⟨x₂⟩ := b.focused C d D v hs hh hr hp hm heq hc'
  exact matched_of_focus (i := (m,m)) (j := (n,n)) v ha a.window.small x₁ x₂

end UniqueCFT.Entropy.Pulse.Variation
end
