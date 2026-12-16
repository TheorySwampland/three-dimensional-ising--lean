module

public import UniqueCFT.Conformal.Modular.Table.Tile.Series
public import UniqueCFT.Conformal.Modular.Table.Tile.Payment

/-! From modified cap measurements and equality of the two planar
rates to the full geometric ray cut for every depth and height. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Table.Tile

open Geometry.Wedge Geometry.RayCut Entropy.Pulse Entropy.PulseWord.Algebra
open Entropy.Sweep UniqueCFT.Modular.Inclusion MeasureTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H}
    {R a b g z : ℝ} {v : Vacuum G.vacuum}

/-- The row estimates are needed only for countably many plateaux
at a single height. Their selected pulse geometries may differ. -/
def Rows (G : Ground H) (v : Vacuum G.vacuum) (R z : ℝ) : Prop :=
  Nonempty (RailMotion G.net G.vacuum R) ∧
    ∃ (r : RailSchedule G.net G.vacuum R) (c : ℝ), 0 < c ∧ c ≤ R/8 ∧
      ∀ n : ℕ, Series r v (c+n) (plateau c n) z

theorem Rows.physical (K : Kinematics G) (D : CutData K.system)
    (hd : ArmLaw (netContact G.vacuum (planeNet G.net) R) g)
    (hz : armSlope (netContact G.vacuum (planeNet G.net) R) = z)
    (hr : Rows G v R z) :
    ∃ c : ℝ, 0 < c ∧ c ≤ R / 8 ∧ ∀ n, Nonempty (Physical K.system R (plateau c n)) := by
  obtain ⟨⟨V⟩,r,c,hc,hb,hs⟩ := hr
  exact ⟨c,hc,hb,fun n => (hs n).physical K D V hd hz (plateau_change hc.le hb n)⟩

/-- The small forward critical gain and one flat planar approximation
are the only matrix inputs to the ray cut. -/
theorem cone (K : Kinematics G) (D : CutData K.system) (v : Vacuum G.vacuum)
    (hm : PlanarLocal (planeNet G.net))
    (h : ∀ᵐ R : ℝ, 0 < R → ∃ g z : ℝ, ArmLaw (netContact G.vacuum (planeNet G.net) R) g ∧
      armSlope (netContact G.vacuum (planeNet G.net) R) = z ∧ Rows G v R z)
    (ha : 0 < a) (hb : 0 < b) : G.net.alg (tube a a b) = G.net.cut (quad a⁻¹) := by
  refine all_cone K v D hm ?_ ha hb
  filter_upwards [h] with R hR
  intro hr
  obtain ⟨_,_,hd,hz,hs⟩ := hR hr
  exact hs.physical K D hd hz

end UniqueCFT.Modular.Table.Tile
end
