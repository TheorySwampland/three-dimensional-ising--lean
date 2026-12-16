module

public import UniqueCFT.Model.BalancedRows
public import UniqueCFT.Model.SidePrice
public import UniqueCFT.Entropy.Pulse.Variation.Segments
public import UniqueCFT.Conformal.Pressure.Variation.Passage
public import UniqueCFT.Conformal.Pressure.Variation.Changes

/-! Assemble all intermediate segment algebras and all four changes
on the physical completed net. The remaining comparison concerns a
single flat lifting interval in the initial frame of the marked word. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Geometry.Wedge Entropy Entropy.Pulse Entropy.PulseWord.Algebra
open Entropy.Pulse.Variation Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {mesh : ℕ → ℝ} {R : WightmanFamily 2} {r : ℝ}
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hR : IsWightmanReconstruction μ R)

/-- Both placements use the same frame and the same index space.
Their intermediate segments are actual transported local algebras. -/
theorem stage_rows_of_narrow
    (hc : IsolatedCost (vacuum R) (planeNet (completedGround hμ hR).net))
    (ht : ThinRange (vacuum R) (planeNet (completedGround hμ hR).net))
    (ho : let G := completedGround hμ hR
      let K := completedKinematics hμ hR
      let v := vacuum_information R
      ∀ {w τ k : ℝ} (s : Speed r w τ k) (V : RailMotion G.net G.vacuum r)
        (c : DiskSeam (V.frames K.system w τ k) r)
        (D : RailSchedule G.net G.vacuum r) (d : Rejoins c V s),
        FiniteArm.FiniteContact G.net G.vacuum r → Gluing G.net r w τ k → TubeDuality G.net s →
        (∀ l : PulseWord.Path, CapSeams G.net (2*r) (duration w l)) → CappedAll G.net r w →
        SidePrices K v c V s → Segments d D v → NarrowOpenings d D v) :
    StageRows (completedKinematics hμ hR) (vacuum_information R) r := by
  intro w τ k s V c D hf hg hdu hcap
  have hp := physical_propagation hμ hR
  have hcov := completed_cover hμ hR r
  have hdual : CappedAll (completedGround hμ hR).net r w := fun l => (hcap l).2
  have d : Rejoins c V s := rejoins hp hcov D.local_net hg hdual c V s
  let C := completed_cuts hμ hR hc
  let v := vacuum_information R
  have hprice : SidePrices (completedKinematics hμ hR) v c V s :=
    completed_side_prices hμ hR hc ht D c V s
  have he : FiniteMoves d D v := SidePrices.finiteMoves hprice C d D
  have hs : Segments d D v := segments (d := d) hp hcov hg hdual hdu hf
    (spatialRepresents v.unit) he
  have hn : NarrowOpenings d D v := ho s V c D d hf hg hdu (fun l => (hcap l).1)
    hdual hprice hs
  have he' : Openings d D v := openings_of_narrow (d := d) C hprice hs hf hg hdu hn
  intro p q he
  exact stages_of_openings (d := d) C hprice he' hs he

end UniqueCFT.GNS
end
