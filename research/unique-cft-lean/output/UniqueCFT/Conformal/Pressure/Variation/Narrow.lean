module

public import UniqueCFT.Conformal.Pressure.Variation.Wide
public import UniqueCFT.Entropy.Pulse.Variation.Paired
public import UniqueCFT.Entropy.Pulse.Variation.Chart
public import UniqueCFT.Entropy.Pulse.Variation.Interpolate

/-! The two pictures of a narrow lift have identical test boxes.
A single intermediate width for both decompositions suffices to
compare their charges, including lifts on the lower rail. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Wedge Geometry.Pulse PulseWord PulseWord.Algebra
open UniqueCFT.Modular.Inclusion Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H} {K : Kinematics G}
    {R h τ k : ℝ} {u : Frames G.net G.vacuum h τ k} {c : DiskSeam u R}
    {V : RailMotion G.net G.vacuum R} {s : Speed R h τ k}

theorem narrow_of_paired (C : CutData K.system)
    (d : Rejoins c V s) (D : RailSchedule G.net G.vacuum R) (v : Vacuum G.vacuum)
    (hs : Segments d D v) (ha : AffinePrices G) (hh : HorizontalRemoval G.net)
    (hr : Sweep.PlanarRigid G.vacuum (planeNet G.net)) (hp : Propagates G.net)
    (hpair : Paired G.net G.vacuum s) : NarrowOpenings d D v := by
  intro l p q r l' r' he hw hw' j i a b t hab hI
  obtain ⟨δ,P,hδ,hP,hchart⟩ := charts he hw hw' j i a b t hab hI
  refine ⟨δ,P,hδ,hP,?_⟩
  intro β hβ hβ' m n hm hn hsing x c w hx h₁ h₂ hw₀ hw₁ hflat hlift
  obtain ⟨z,hj,hj'⟩ := hchart β hβ hβ' m n hm hn hsing x c w hx h₁ h₂ hw₀ hw₁ hflat hlift
  have hmn := hm.order hn hsing.mono
  have hfix := hm.same_fixed hn
  obtain ⟨w',hw',hc,hc'⟩ := hpair hmn hfix hj hj'
  exact hj.matched_wide hj' C d D v hs ha hh hr hp hmn hfix hw' hc hc'

end UniqueCFT.Entropy.Pulse.Variation
end
