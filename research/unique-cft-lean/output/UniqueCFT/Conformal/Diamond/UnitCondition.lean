module

public import UniqueCFT.Conformal.Diamond.CommonDomain

/-! Graph closure of the diamond identity at one fixed profile. Only
the action of one actual modular group is closed at a time. The vector
at the origin is a limit of finite linear combinations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Filter
open scoped Topology

variable {μ : FieldLaw} {R : WightmanFamily 2} {Δ : ℝ}

/-- A single profile with transported orbital derivatives. -/
def UnitCondition (hR : IsWightmanReconstruction μ R) (hs : IsScaleCovariant μ Δ)
    (M : ℝ → ModularAction (GNS.space R)) (p : Profile) (L : ℝ) : Prop :=
  ∃ K : Point 2 → Point 2 → GNS.space R, (unitReading hR hs p K).Pullback L ∧
    ∀ S : ℝ, 0 < S → L < 2*S → ∀ x : Point 2,
      HasDerivAt (fun t => (M S).V t (GNS.translation R x (GNS.one R p.test)))
        (GNS.translation R x (centered K S (-x))) 0

variable {hR : IsWightmanReconstruction μ R} {hs : IsScaleCovariant μ Δ}
    {M : ℝ → ModularAction (GNS.space R)} {d : CommonDomain hR hs M} {p : Profile}

/-- The profile need not belong to the original common domain. -/
theorem CommonDomain.Approximates.unitCondition (ha : d.Approximates p)
    (hg : ∀ S : ℝ, 0 < S → (M S).GroupLaw) :
    UnitCondition hR hs M p d.L := by
  obtain ⟨c, ξ, hc, hL, ht, hξ⟩ := ha
  let u := fun n => d.values (ξ n)
  have hu : Reading.Sampled u d.L c := ⟨fun n => d.pullback (ξ n), hc, hL, hξ⟩
  obtain ⟨Q, hQ⟩ := cauchySeq_tendsto_of_complete hu.origin
  obtain ⟨hd, hb, hp⟩ := d.ordinary_limits ht hu
  let w := unitReading hR hs p (fun _ _ => 0)
  let K := vertical w.P w.D w.B Q
  refine ⟨K, vertical_pullback w.P w.D w.B Q d.L, fun S hS hS' x => ?_⟩
  have hy : Tendsto (fun n => centered (u n).K S (-x)) atTop (𝓝 (centered K S (-x))) := by
    rw [show K = vertical w.P w.D w.B Q by rfl, centered_vertical]
    simp_rw [fun n => (hu.formula n).centered x hS hS' hc hL]
    exact ((hp time).const_smul (S/2)).sub (((((hQ.add (hd.const_smul (x 0))).add
      (hp (realTimeVector x))).add ((hb 0).const_smul (x 1))).add
        ((hb 1).const_smul (x 2))).const_smul S⁻¹)
  apply (hg S hS).closed (((GNS.translation R x).continuous.tendsto _).comp ht)
    (((GNS.translation R x).continuous.tendsto _).comp hy)
  exact Eventually.of_forall fun n => d.local_derivative S hS hS' x (ξ n)

end UniqueCFT.Diamond
end
