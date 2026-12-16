module

public import UniqueCFT.Conformal.Pressure.Variation.ChartMap
public import UniqueCFT.Conformal.Pressure.Variation.Direct
public import UniqueCFT.Entropy.Pulse.CappedNet

/-! Rejoin the two exterior arms and the opposite rail, then transport
the resulting identities to each of the two common local charts.
Only the original cap seams are used for the rejoining identity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Placement

open Geometry.Wedge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {ι : Type*} [Preorder ι] {r : RailFamily Ω ι}

theorem exterior_join (a : Placement r) (i : Bool) (m : ι) :
    join (r.moving i m) (join (r.fixed i m) (join a.left a.right)) =
      (a.segment m).commutant := by
  rw [a.piece,r.outer_eq i,cap,VonNeumannAlgebra.commutant_commutant,join_assoc]

theorem rejoin_moving (a : Placement r) (i : Bool) (m : ι)
    (hc : ClosedOver (r.moving i m) (r.fixed i m)) :
    join (a.segment m) (join (r.fixed i m) (join a.left a.right)) =
      (r.moving i m).commutant := by
  have he : join (a.segment m) (join a.left a.right) = cap (r.moving i m) (r.fixed i m) := by
    rw [cap,← r.outer_eq,← a.whole,cap,VonNeumannAlgebra.commutant_commutant]
  rw [join_comm (r.fixed i m),← join_assoc,he,hc.rejoin]

end UniqueCFT.Entropy.PulseWord.Algebra.Placement

namespace UniqueCFT.Entropy.Pulse.Variation.Chart

open Geometry.Wedge Geometry.Pulse PulseWord PulseWord.Algebra Pressure
open UniqueCFT.Modular.Inclusion Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H} {R h τ k x c w t : ℝ}
    {u : Frames G.net G.vacuum h τ k} {C : DiskSeam u R}
    {V : RailMotion G.net G.vacuum R} {s : Speed R h τ k} {l p q r : Path}
    {he : Path.endpoint p = Path.endpoint q} {hw : Path.Straight (l++p++r)}
    {m n : Index s p q} {i : Bool}

theorem joins (a : Chart he hw m n i x c w t) (K : Kinematics G) (C' : CutData K.system)
    (d : Rejoins C V s) (D : RailSchedule G.net G.vacuum R) (v : Vacuum G.vacuum)
    (hs : Segments d D v) (hc : CapSeams G.net (2*R) (duration h (l++p++r)))
    (heq : m.val (!i) = n.val (!i)) :
    let A := view p m.val R h τ k i x c t
    let A' := view p n.val R h τ k i x c t
    let B := screen he hw m i x c t
    let g := skyline s l p r m.val i x c t
    let f := rise m.val n.val i x t
    join (G.net.alg (opposite g)) (G.net.alg B) = (G.net.alg A).commutant ∧
    join (G.net.alg (opposite (g+f))) (G.net.alg B) = (G.net.alg A').commutant ∧
    join (G.net.alg A) (G.net.alg B) = G.net.cut g ∧
    Apart (G.net.alg A) (G.net.alg B) := by
  let F := lensMap K v.unit V u l i x c a.positive
  let b := placement d he hw D v
  let z := family d he hw D v
  have h₀ := congrArg F.map (b.exterior_join i m)
  have h₁ := b.exterior_join i n
  have he' : z.fixed i m = z.fixed i n := by
    rw [RailFamily.fixed,RailFamily.fixed,moving_eq d he hw D v heq]
  rw [← he'] at h₁
  have h₁' := congrArg F.map h₁
  have hcl : ClosedOver (z.moving i m) (z.fixed i m) := by
    have h' := (pair he hw m).property
    have hco := closedOver_of_rejoin
      (Capped.rail_apart G.locality (pair he hw m).val i)
      (Capped.apart G.locality (pair he hw m).val i) (Capped.rejoin C' hc h' i)
    exact hco
  have h₂ := congrArg F.map (b.rejoin_moving i m hcl)
  rw [F.map_join,F.map_commutant,a.map_old K d D v,a.map_screen K d D v,
    a.map_initial K d D v hs] at h₀
  rw [F.map_join,F.map_commutant,a.map_new K d D v,a.map_screen K d D v,
    a.map_final K d D v hs] at h₁'
  rw [F.map_join,F.map_commutant,a.map_initial K d D v hs,a.map_screen K d D v,
    a.map_old K d D v,Budget.commutant_opposite C' a.window.remote_small.continuous
      a.window.remote_small.subquadratic] at h₂
  exact ⟨h₀,h₁',h₂,Apart.symm ((le_join_right _ _).trans_eq h₀)⟩

end UniqueCFT.Entropy.Pulse.Variation.Chart
end
