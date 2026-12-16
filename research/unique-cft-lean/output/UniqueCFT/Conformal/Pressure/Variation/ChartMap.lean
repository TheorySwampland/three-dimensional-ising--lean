module

public import UniqueCFT.Conformal.Pressure.Variation.Lens
public import UniqueCFT.Conformal.Pressure.Budget.ArmTests
public import UniqueCFT.Entropy.Pulse.Variation.Window

/-! Both placements use the same algebra coordinates on the two
middle shapes. The variable exterior rail and fixed remainder use
the chart of the corresponding whole word. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Wedge Geometry.Pulse PulseWord PulseWord.Algebra Pressure
open UniqueCFT.Modular.Inclusion Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H} {R h τ k x c w t : ℝ}
    {u : Frames G.net G.vacuum h τ k} {C : DiskSeam u R}
    {V : RailMotion G.net G.vacuum R} {s : Speed R h τ k} {l p q r : Path}
    {he : Path.endpoint p = Path.endpoint q} {hw : Path.Straight (l++p++r)}
    {m n : Index s p q} {i : Bool}

theorem moving_open {a L : ℝ} (z : Rails a L) (i : Bool) : IsOpen (movingRegion z i) := by
  cases i
  · exact z.open_lower
  · exact z.open_upper

namespace Chart

variable (a : Chart he hw m n i x c w t) (K : Kinematics G)
    (d : Rejoins C V s) (D : RailSchedule G.net G.vacuum R) (v : Vacuum G.vacuum)

private theorem rail_alg (he : Path.endpoint p = Path.endpoint q)
    (hw : Path.Straight (l++p++r)) (m : Index s p q) (i : Bool) :
    (family d he hw D v).moving i m = G.net.alg (movingRegion (pair he hw m).val i) := by
  cases i <;> rfl

theorem map_old :
    (lensMap K v.unit V u l i x c a.positive).map ((family d he hw D v).moving i m) =
      oppositeCut G.net (skyline s l p r m.val i x c t) := by
  rw [rail_alg,LensMap.map_alg _ _ (moving_open _ _),a.old]
  rfl

theorem map_new :
    (lensMap K v.unit V u l i x c a.positive).map ((family d he hw D v).moving i n) =
      oppositeCut G.net (skyline s l p r m.val i x c t + rise m.val n.val i x t) := by
  rw [rail_alg,LensMap.map_alg _ _ (moving_open _ _),a.new]
  rfl

private theorem map_middle (hs : Segments d D v) (j : Index s p q) :
    (lensMap K v.unit V u l i x c a.positive).map ((placement d he hw D v).segment j) =
      G.net.alg (view p j.val R h τ k i x c t) := by
  have hj : ∀ i, Layer.Lip (j.val i) := j.property.elim Outward.lip Outward.lip
  rw [hs he hw j,lensMap_place,LensMap.map_alg _ _ (middle_regular h τ k p hj).open_body]
  rfl

theorem map_initial (hs : Segments d D v) :
    (lensMap K v.unit V u l i x c a.positive).map ((placement d he hw D v).segment m) =
      G.net.alg (view p m.val R h τ k i x c t) :=
  a.map_middle K d D v hs m

theorem map_final (hs : Segments d D v) :
    (lensMap K v.unit V u l i x c a.positive).map ((placement d he hw D v).segment n) =
      G.net.alg (view p n.val R h τ k i x c t) :=
  a.map_middle K d D v hs n

theorem map_screen :
    (lensMap K v.unit V u l i x c a.positive).map
      (join ((family d he hw D v).fixed i m)
        (join (placement d he hw D v).left (placement d he hw D v).right)) =
      G.net.alg (screen he hw m i x c t) := by
  have hh : join (placement d he hw D v).left (placement d he hw D v).right =
      G.net.alg (arms R h τ k l p r) := (Budget.arms_eq C V l p r).symm
  have ht : (family d he hw D v).cap = G.net.alg (tails (2*R) (duration h (l++p++r))) := rfl
  rw [hh,RailFamily.fixed,ht,rail_alg,← alg_union _ (moving_open _ _) (open_tails _ _),
    ← alg_union _ ((moving_open _ _).union (open_tails _ _)) (open_arms _ _ _ _ _ _ _),
    LensMap.map_alg _ _
      (((moving_open _ _).union (open_tails _ _)).union (open_arms _ _ _ _ _ _ _))]
  rfl

end Chart
end UniqueCFT.Entropy.Pulse.Variation
end
