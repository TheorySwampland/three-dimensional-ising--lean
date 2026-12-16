module

public import UniqueCFT.Conformal.Pressure.Variation.Price
public import UniqueCFT.Conformal.Pressure.Budget.ArmSide
public import UniqueCFT.Conformal.Pressure.Budget.ArmTests
public import UniqueCFT.Entropy.Pulse.Variation.ArmClear
public import UniqueCFT.Entropy.Pulse.StationSlice

/-! The marked patch price on the actual two exterior arms,
the two infinite tails and the fixed opposite rail. The graph is
chosen at the target of the one-sided approximation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Wedge Geometry.Pulse PulseWord PulseWord.Algebra Pressure
open UniqueCFT.Modular.Inclusion Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {K : Kinematics G} {R h τ k : ℝ}
    {u : Frames G.net G.vacuum h τ k}
    {s : Speed R h τ k} {l p r : Path} {f : Shape}
    {a : Rails (2*R) (duration h (l++p++r))} {F : Slice}

theorem Placed.apart_arms (ha : Placed s l p r f a) (hf : Outward s p f)
    (hw : Path.Straight (l++p++r)) (hF : StationGraph s l p r a F)
    (c : DiskSeam u R) (V : RailMotion G.net G.vacuum R)
    (hg : Gluing G.net R h τ k) :
    Apart (exterior G.net a) (G.net.alg (arms R h τ k l p r)) := by
  refine (apart_exterior G.locality (G.net.mono (ha.arm_channel hf hw hF)) ?_).symm
  rw [Budget.arms_eq c V]
  exact (s.whole_tails G.locality hw).mono
    ((le_join_right _ _).trans_eq (V.segment_join u hg l p r)) le_rfl

variable [TopologicalSpace.SeparableSpace H]

theorem side_prices (D : CutData K.system) (v : Vacuum G.vacuum)
    (c : DiskSeam u R) (V : RailMotion G.net G.vacuum R) (s : Speed R h τ k)
    (d : RailSchedule G.net G.vacuum R) (ht : Budget.LocalTest G (2*R))
    (hc : ∀ side w, Nonempty (CompactTests G.net (pathArm R h τ k side w)))
    (hg : Gluing G.net R h τ k) : SidePrices K v c V s := by
  intro l p r f a hw hf hu ha j I hI hsub
  obtain ⟨F,hF⟩ := s.station_slice l p r hw a hu ha hf
  have hi := ha.arm_channel hf hw hF
  have hk := ha.arms_compact hf hw hF
  have hb := ha.apart_arms hf hw hF c V hg
  let ct := Budget.armTests v c V hc l p r
  have ho := open_arms R h τ k l p r
  rw [← Budget.arms_eq c V]
  obtain ⟨B,hB⟩ := LocalRoom.cover K v.unit (MixedCut.of_cutData D v.unit) hI
    (X := (feeFrame K v V j).map
      (join (Capped.fixed G.net a j) (G.net.alg (arms R h τ k l p r))))
    (b := feeProfile a j) (by
      intro x hx
      have hm := hsub hx
      have hx' := marked_interior s hw j hm
      cases j
      · exact ht.lower_arm D V v.unit hu hx' ho (Budget.swappedArmTests D v d hu ho ct hb)
          hi hk (ha.lower_clear hf hw hF hm)
      · exact ht.upper_arm hu hx' ho (Budget.lowerArmTests v d hu ho ct hb)
          hi hk (ha.upper_clear hf hw hF hm))
  exact ⟨B,hB.nonneg,hB⟩

end UniqueCFT.Entropy.Pulse.Variation
end
